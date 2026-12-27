"""Create a new local DAO with an ephemeral signer. Separate from the market history tests."""
from solders.compute_budget import set_compute_unit_limit
from solders.token.associated import get_associated_token_address as ata
from bridge import (fresh_vm, getkey, addr, load, a, create, send, TOKEN, SYS, Keypair,
                    Pubkey, Account, Instruction, Transaction, FailedTransactionMetadata)
from bootstrap import provide
from settlement import u128, disc, PRICE, DURATION
from replay_sbf import read_fixture, check
from struct import pack
ATA = Pubkey.from_string('ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL')

def new_mint(vm,payer):
    mint=Keypair()
    create(vm,payer,mint,82,TOKEN)
    data=bytes([20,6])+bytes(payer.pubkey())+bytes(1)
    send(vm,payer,Instruction(TOKEN,data,[a(mint.pubkey(),'w')]),'local mint',verbose=False)
    return mint.pubkey()

def initialize(vm=None,payer=None,base=None,*,program_loader=load):
    """Create an isolated DAO or reuse a six-decimal fixed mint from local Genesis."""
    if vm is None:
        check(payer is None and base is None,'existing mint and payer require their original VM')
        vm,payer=fresh_vm()
    else:
        check(payer is not None and base is not None,'missing payer or fixed base mint')
        account=vm.get_account(base)
        check(account is not None and account.owner==TOKEN and len(account.data)==82,
              'expected an existing SPL mint')
        check(account.data[:4]==bytes(4) and account.data[44:50]==bytes([6,1,0,0,0,0]),
              'expected fixed six-decimal base with no freeze authority')
    f=read_fixture()
    creator=Keypair()
    fut=getkey(f,'metaOwner')
    sq=getkey(f,'squadsOwner')
    for name,key in [('squads',sq),('futarchy',fut)]:
        vm.add_program(key,program_loader(name))
    # Synthetic global state, with a mock treasury and a local creation fee.
    conf=addr(sq,b'multisig',b'program_config')
    treasury=Pubkey.new_unique()
    vm.set_account(treasury,Account(5_000_000,b'',SYS))
    data=(disc('account:ProgramConfig')+bytes(Pubkey.new_unique())+pack('<Q',1_000_000)
          +bytes(treasury)+bytes(64))
    vm.set_account(conf,Account(9_000_000,data,sq))
    if base is None:
        base=new_mint(vm,payer)
    quote=new_mint(vm,payer)
    dao=addr(fut,b'dao',creator.pubkey(),pack('<Q',1))
    ms=addr(sq,b'multisig',b'multisig',dao)
    vault=addr(sq,b'multisig',ms,b'vault',bytes(1))
    limit=addr(sq,b'multisig',ms,b'spending_limit',dao)
    ba,qa=ata(dao,base),ata(dao,quote)
    event=addr(fut,b'__event_authority')
    metas=[a(dao,'w'),a(creator.pubkey(),'s'),a(payer.pubkey(),'sw'),a(SYS),a(base),a(quote),
           a(ms,'w'),a(vault),a(sq),a(conf),a(treasury,'w'),a(limit,'w'),a(ba,'w'),a(qa,'w'),
           a(TOKEN),a(ATA),a(event),a(fut)]
    payload=disc('global:initialize_dao')+u128(PRICE//10)+u128(PRICE//500)+pack(
        '<IQQQHIQB',0,5_000*10**6,50_000*10**6,100*10**6,300,DURATION,1,0)
    ix=Instruction(fut,payload,metas)
    tx=Transaction.new_signed_with_payer([set_compute_unit_limit(650000),ix],
        payer.pubkey(),[payer,creator],vm.latest_blockhash())
    check(len(bytes(tx))<=1232 and tx.verify_with_results()==[True,True],'invalid init transaction')
    result=vm.send_transaction(tx)
    if isinstance(result,FailedTransactionMetadata):
        raise AssertionError(f'initialize failed {result.err()}\n'+'\n'.join(result.meta().logs()[-13:]))
    check(vm.get_account(dao).owner==fut and vm.get_account(ms).owner==sq,'wrong owner')
    check(vm.get_account(dao).data[:9]==disc('account:Dao')+bytes(1),'wrong DAO')
    check(vm.get_account(ms).data[8:40]==bytes(dao),'wrong create key')
    check(vm.get_balance(treasury)==6_000_000,'synthetic creation fee')
    for key in (ba,qa):
        check(vm.get_account(key).owner==TOKEN and vm.get_account(key).data[64:72]==bytes(8),'bad ATA')
    print(f'PASS  new empty DAO + Squads multisig, signed by creator and payer, {result.compute_units_consumed()} CU')
    return vm,payer,fut,sq,dao,ms,base,quote,ba,qa

if __name__=='__main__':
    vm,payer,fut,sq,dao,ms,base,quote,ba,qa=initialize()
    provide(vm,payer,fut,dao,base,quote,ba,qa,3_000_000_000,base_amount=30_000_000_000)
    print('PASS  first deposit after DAO creation, with a separate LP and synthetic source balances')
