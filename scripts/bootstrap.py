"""Verify the first spot deposit with the pinned local Futarchy fixture."""
from hashlib import sha256
from struct import pack, unpack_from

from solders.account import Account
from solders.instruction import AccountMeta, Instruction
from solders.keypair import Keypair
from solders.pubkey import Pubkey
from solders.token import ID as TOKEN
from solders.token.associated import get_associated_token_address as ata
from solders.transaction import Transaction
from solders.transaction_metadata import FailedTransactionMetadata

from replay_sbf import check, read_fixture
from settlement import disc, u128, PRICE, DURATION, NOW, START, pool

SYS = Pubkey.default()

def pda(program,*seeds):
    return Pubkey.find_program_address([bytes(s) for s in seeds],program)[0]

def token_account(vm,owner,mint,quantity):
    address=ata(owner,mint)
    data=bytes(mint)+bytes(owner)+pack('<Q',quantity)+bytes(36)+b'\1'+bytes(56)
    vm.set_account(address,Account(9_000_000,data,TOKEN))
    return address

def provide(vm,payer,fut,dao,base,quote,ba,qa,amount,*,base_amount=None,authority=None,refuse=False):
    """A local LP receives two already settled test balances. No insurance account is present."""
    lp=Keypair()
    key=lp.pubkey()
    position_owner=authority or key
    base_amount=amount if base_amount is None else base_amount
    srcb=token_account(vm,key,base,base_amount)
    srcq=token_account(vm,key,quote,amount)
    position=pda(fut,b'amm_position',dao,position_owner)
    event=pda(fut,b'__event_authority')
    check(vm.get_account(position) is None,'expected a new liquidity position')
    check(vm.get_account(dao).data[109:157]==bytes(48),'expected empty spot reserves and zero LP units')
    keys=[dao,key,srcb,srcq,payer.pubkey(),SYS,ba,qa,position,TOKEN,event,fut]
    metas=[AccountMeta(k,i in (1,4),i in (0,2,3,4,6,7,8)) for i,k in enumerate(keys)]
    data=disc('global:provide_liquidity')+pack('<QQ',amount,base_amount)+bytes(16)+bytes(position_owner)
    ix=Instruction(fut,data,metas)
    tx=Transaction.new_signed_with_payer([ix],payer.pubkey(),[payer,lp],vm.latest_blockhash())
    tracked=[dao,srcb,srcq,ba,qa,position]
    before=[vm.get_account(k) for k in tracked]
    result=vm.send_transaction(tx)
    failed=isinstance(result,FailedTransactionMetadata)
    meta=result.meta() if failed else result
    logs='\n'.join(meta.logs())
    check(f'Program {fut} invoke [1]' in logs,'Futarchy not invoked')
    check(failed==refuse,f'unexpected LP result {result}')
    if refuse:
        check(before==[vm.get_account(k) for k in tracked],'rejected LP changed state')
        check('RequireGteViolated' in logs or '2506' in logs,'unexpected refusal '+logs)
        print('PASS  first deposit refused at',amount,'raw quote units, balances unchanged')
        return
    check(unpack_from('<QQ',vm.get_account(dao).data,109)==(amount,base_amount),'wrong reserve amounts')
    check(vm.get_account(dao).data[141:157]==u128(amount*10**9),'wrong total LP units')
    bal=lambda addr:unpack_from('<Q',vm.get_account(addr).data,64)[0]
    check([bal(k) for k in (srcb,srcq,ba,qa)]==[0,0,base_amount,amount],'SPL transfers failed')
    pos=vm.get_account(position)
    check(pos.owner==fut and pos.data[:40]==disc('account:AmmPosition')+bytes(dao),'position account')
    check(pos.data[72:88]==u128(amount*10**9),'wrong allocated LP units')
    owner=Pubkey.from_bytes(pos.data[40:72])
    check(owner==key,'unexpected position authority for the pinned program')
    print(f'PASS  initial spot {base_amount} base + {amount} quote units, LP authority = provider, '
          f'requested recipient matches = {owner==position_owner}, {meta.compute_units_consumed()} CU')
    return position

def first_deposit_test(amount,base_amount,alternate=False):
    from bridge import fresh_vm,load,getkey
    vm,payer=fresh_vm()
    f=read_fixture()
    fut,sq,dao,vault=[getkey(f,k) for k in ('metaOwner','squadsOwner','dao','vault')]
    vm.add_program(fut,load('futarchy'))
    creator=bytes([7])*32
    _,bump=Pubkey.find_program_address([b'dao',creator,pack('<Q',1)],fut)
    ms=pda(sq,b'multisig',b'multisig',dao)
    base,quote=[Pubkey.from_bytes(bytes([n])*32) for n in (21,22)]
    ba=token_account(vm,dao,base,0)
    qa=token_account(vm,dao,quote,0)
    oracle=pool(PRICE)[:100]
    amm=bytes(1)+oracle+bytes(48)+bytes(base)+bytes(quote)+bytes(ba)+bytes(qa)
    data=(disc('account:Dao')+amm+pack('<Q32sB',1,creator,bump)+bytes(ms)+bytes(vault)
          +bytes(base)+bytes(quote)+pack('<IHI',7,300,DURATION)+u128(PRICE)+u128(PRICE//50)
          +pack('<IQQQQB',0,1,1,1,20,0)+bytes(640))
    vm.set_account(dao,Account(20_000_000,data,fut))
    return provide(vm,payer,fut,dao,base,quote,ba,qa,amount,base_amount=base_amount,
                   authority=vault if alternate else None,refuse=amount<100000)

if __name__=='__main__':
    first_deposit_test(99_999,999_990)
    first_deposit_test(100_000,1_000_000)
    first_deposit_test(3_000_000_000,30_000_000_000,True)
    first_deposit_test(10_000_000_000,100_000_000_000)
