"""Check funding before versus after opening spot on a new synthetic DAO.

The program config, an active Squads proposal and empty conditional vault
accounts are local test state. All mints, LP deposits and launches use
disposable signers and actual Solana programs inside LiteSVM.
"""
from struct import pack,unpack_from
from solders.compute_budget import set_compute_unit_limit
from solders.token.associated import get_associated_token_address as ata
from create_dao import initialize,ATA
from settlement import disc,VAULT
from bridge import (Keypair,Account,Instruction,Pubkey,Transaction,FailedTransactionMetadata,
                    SYS,TOKEN,a,addr,send,check,read)

U=10**6

def test(staged, *, context=None, lp_signer=None, staker_signer=None, expect_blocked=False,
         active_proposal=None, funded_position=None, prepare_vaults=None, typed=False):
    """Use synthetic mint funding by default, or real recipient balances in an existing bank."""
    linked=context is not None
    if linked:
        check(not staged and (lp_signer is not None) != (funded_position is not None)
              and staker_signer is not None,
              'linked mode needs one LP and one staker')
    else:
        check(not expect_blocked and lp_signer is None and staker_signer is None
              and active_proposal is None and funded_position is None,
              'recipient signers require a Genesis context')
    check(not expect_blocked or funded_position is None, 'cannot block existing deposit')
    vm,payer,fut,sq,dao,ms,base,quote,ba,qa=context if linked else initialize()
    pk=payer.pubkey()
    event=addr(fut,b'__event_authority')

    def call(name,accounts,args=b'',signer=None,error=None,remaining=()):
        ix=Instruction(fut,disc('global:'+name)+args,[*accounts,a(event),a(fut),*remaining])
        signers=[payer] if signer is None else [payer,signer]
        tx=Transaction.new_signed_with_payer([set_compute_unit_limit(500000),ix],pk,signers,vm.latest_blockhash())
        check(all(tx.verify_with_results()) and len(bytes(tx))<=1232,'bad transaction')
        before={m.pubkey:vm.get_account(m.pubkey) for m in accounts if m.is_writable and m.pubkey!=pk}
        result=vm.send_transaction(tx)
        if isinstance(result,FailedTransactionMetadata):
            logs='\n'.join(result.meta().logs())
            check(error and error in logs, f'{name}: {result.err()}\n'+logs[-1300:])
            check(all(vm.get_account(k)==v for k,v in before.items()), 'refusal must be atomic')
            print('PASS  expected refusal',name,error)
            return
        check(error is None,'expected '+str(error))
        print('PASS ',name,result.compute_units_consumed(),'CU')

    def funded(owner,mint,amount):
        check(not (linked and mint==base and amount),'cannot issue additional fixed COIN')
        destination=ata(owner,mint)
        metas=[a(pk,'sw'),a(destination,'w'),a(owner),a(mint),a(SYS),a(TOKEN)]
        send(vm,payer,Instruction(ATA,b'\x01',metas),'create ATA',verbose=False)
        if amount:
            mint_ix=Instruction(TOKEN,pack('<BQ',7,amount),[a(mint,'w'),a(destination,'w'),a(pk,'s')])
            send(vm,payer,mint_ix,'issue local test tokens',verbose=False)
        return destination

    def balance(key):
        return unpack_from('<Q',vm.get_account(key).data,64)[0]

    def deposit(coins,cash,subsequent=False):
        lp=lp_signer if linked else Keypair()
        key=lp.pubkey()
        pos=addr(fut,b'amm_position',dao,key)
        b=ata(key,base) if linked else funded(key,base,coins)
        q=funded(key,quote,cash)
        starting=balance(b)
        accounts=[a(dao,'w'),a(key,'s'),a(b,'w'),a(q,'w'),a(pk,'sw'),a(SYS),
                  a(ba,'w'),a(qa,'w'),a(pos,'w'),a(TOKEN)]
        def args(max_base):
            return pack('<QQ',cash,max_base)+int(subsequent).to_bytes(16,'little')+bytes(key)
        if subsequent:
            call('provide_liquidity',accounts,args(coins-1),lp,'RequireGteViolated')
        if expect_blocked:
            check(starting==0 and balance(q)==cash,'expected an unfunded COIN account only')
            call('provide_liquidity',accounts,args(coins),lp,'insufficient funds')
            check(vm.get_account(pos) is None and balance(q)==cash, 'failed LP retained funds')
            return None
        call('provide_liquidity',accounts,args(coins),lp)
        lpdata=vm.get_account(pos).data
        check(lpdata[8:72]==bytes(dao)+bytes(key),'unverified LP recipient')
        check(int.from_bytes(lpdata[72:88],'little')==cash*10**9,'unexpected LP units')
        check(balance(b)==starting-coins and balance(q)==0,'unexpected LP source balances')
        return pos

    initial=3000 if staged else 10000
    positions=[funded_position if funded_position is not None else deposit(10*initial*U,initial*U)]
    if expect_blocked:
        check(vm.get_account(dao).data[8]==0 and vm.get_account(dao).data[109:157]==bytes(48),
              'failed funding changed spot reserves or LP units')
        check(balance(ba)==balance(qa)==0,'failed funding changed DAO token accounts')
        return None
    squad=active_proposal
    if squad is None:
        # A synthetic active proposal for standalone tests of the DAO / LP logic.
        squad,sb=Pubkey.find_program_address([b'multisig',bytes(ms),b'transaction',pack('<Q',1),b'proposal'],sq)
        s=disc('account:Proposal')+bytes(ms)+pack('<QBqB',1,1,2300,sb)+bytes(204)
        vm.set_account(squad,Account(9_000_000,s,sq))
    else:
        s=vm.get_account(squad)
        check(s.owner==sq and s.data[:40]==disc('account:Proposal')+bytes(ms) and s.data[48]==1,
              'expected active Squads proposal for this DAO')
    prop=addr(fut,b'proposal',squad)
    qid=bytes([42])*32
    question=addr(VAULT,b'question',qid,prop,b'\2')
    def put(key,owner,data):
        vm.set_account(key,Account(9_000_000,data,owner))

    def side(mint):
        cv,cb=Pubkey.find_program_address([b'conditional_vault',bytes(question),bytes(mint)],VAULT)
        fail,win=[addr(VAULT,b'conditional_token',cv,bytes([i])) for i in range(2)]
        for c in (fail,win):
            put(c,TOKEN,pack('<I32sQBB',1,bytes(cv),0,6,1)+bytes(36))
        put(cv,VAULT,disc('account:ConditionalVault')+bytes(question)+bytes(mint)+bytes(ata(cv,mint))
            +pack('<I',2)+bytes(fail)+bytes(win)+pack('<BBQ',cb,6,1))
        return cv,win,fail

    if prepare_vaults is None:
        put(question,VAULT,disc('account:Question')+qid+bytes(prop)+pack('<4I',2,0,0,0))
        bv,pbm,fb=side(base)
        qv,pq,fq=side(quote)
    else:
        (bv,pbm,fb),(qv,pq,fq)=prepare_vaults(vm,payer,prop,qid,question,base,quote)
    extra=[]
    if typed:
        check(active_proposal is not None, 'typed proposals require a Squads vault transaction')
        tx=addr(sq,b'multisig',ms,b'transaction',s.data[40:48])
        check(vm.get_account(tx).owner == sq, 'missing vault transaction')
        extra=[a(ms),a(tx)]
    call('initialize_proposal',[a(prop,'w'),a(squad),*extra,a(dao,'w'),a(question),
                                a(qv),a(bv),a(pk,'s'),a(pk,'sw'),a(SYS)])
    staker=staker_signer if linked else Keypair()
    who=staker.pubkey()
    src=ata(who,base) if linked else funded(who,base,100*U)
    before_stake=balance(src)
    dst=funded(prop,base,0)
    staked=addr(fut,b'stake',prop,who)
    call('stake_to_proposal',[a(prop,'w'),a(dao,'w'),a(src,'w'),a(dst,'w'),a(staked,'w'),
         a(who,'s'),a(pk,'sw'),a(TOKEN),*([] if typed else [a(ATA)]),a(SYS)],pack('<Q',100*U),staker)
    check(balance(src)==before_stake-100*U and balance(dst)==100*U,'stake balance mismatch')
    outcomes=[pbm,pq,fb,fq]
    launch=[a(prop,'w'),a(bv),a(qv),*[a(k) for k in outcomes],a(dao,'w'),a(pk,'sw'),
            *[a(ata(dao,k),'w') for k in outcomes],*([a(ms),a(squad)] if typed else []),
            a(SYS),a(TOKEN),a(ATA)]
    if staged:
        call('launch_proposal',launch,error='InsufficientLiquidity')
        positions.append(deposit(70000*U+1,7000*U,True))
    expected=(10000*U,100000*U+int(staged))
    check(unpack_from('<2Q',vm.get_account(dao).data,109)==expected,'unexpected spot pair')
    lp_before=[vm.get_account(p) for p in positions]
    # ExecuteArbitrary requires the bound Squads transaction after the event CPI keys.
    call('launch_proposal',launch,remaining=[a(tx)] if typed else [])
    data=vm.get_account(dao).data
    check(data[8]==1 and vm.get_account(prop).data[52]==1,'launch did not open a proposal')
    check(unpack_from('<2Q',data,109)==(5000*U,50000*U+int(staged)),'spot rounding')
    for offset in (109+132,109+2*132):
        check(unpack_from('<2Q',data,offset)==(5000*U,50000*U),'conditional reserves')
    check(lp_before==[vm.get_account(p) for p in positions],'launch modified LP positions')
    print('PASS  launch with',len(positions),'LP(s), raw deposits',expected,'(quote, base)')
    print('PASS  conditional reserves 50000 COIN and 5000 USDC, extra base units left in spot:',int(staged))
    return prop

if __name__=='__main__':
    for staged in [False,True]:
        print('Two separate LPs' if staged else 'One upfront deposit')
        test(staged)
