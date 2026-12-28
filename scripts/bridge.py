"""Offline signed Squads -> DecisionGov -> Percolator test. No RPC or wallet."""
from hashlib import sha256
from struct import pack, unpack_from
import argparse
import solders
from solders.account import Account
from solders.compute_budget import set_compute_unit_limit
from solders.instruction import AccountMeta, Instruction
from solders.keypair import Keypair
from solders.litesvm import LiteSVM
from solders.pubkey import Pubkey
from solders.system_program import create_account
from solders.transaction import Transaction
from solders.transaction_metadata import FailedTransactionMetadata
from replay_sbf import ROOT, PROPOSAL, read_fixture, check

DIGEST = {
    'DecisionGov': '1f03a788fe06ad102c9d5923ed0bbe62f1e7751defba2783445bf3a7cdb2aa6d',
    'squads': 'dec8d3e0fae58c7c8f2416e5f67c25e673f047afd6dd2bba4a47e0b29a01d34c',
    'futarchy': '085fd650747e7c1a0dc15f3d455f60edf165ed08faab744b2b99efe99960497a',
    'incentives_module': 'f2673806f4453375fffeb4320de7bd0bf233f88a46b91967ab9697278054214e'
}
SYS = Pubkey.default()
TOKEN = Pubkey.from_string('TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA')
def public(n):
    return Pubkey.from_bytes(bytes([n])*32)

INC = public(90)
ASSETS = [public(91), public(92)]
RPROG = public(93)

def load(name):
    binary = (ROOT/'build'/(name+'.so')).read_bytes()
    check(sha256(binary).hexdigest() == DIGEST[name], 'unexpected binary '+name)
    return binary

def addr(owner,*seeds):
    return Pubkey.find_program_address([bytes(x) for x in seeds],owner)[0]

def a(key,flags=''):
    return AccountMeta(key,'s' in flags,'w' in flags)

def getkey(f,k):
    return Pubkey.from_bytes(f[k])

def send(vm,payer,ix,label,*additional,refuse=False,require_cpi=None,verbose=True,cu_limit=None):
    instructions = [ix] if cu_limit is None else [set_compute_unit_limit(cu_limit), ix]
    tx = Transaction.new_signed_with_payer(instructions,payer.pubkey(),[payer,*additional],vm.latest_blockhash())
    check(tx.verify_with_results() == [True]*(1+len(additional)), 'invalid test signature')
    check(len(bytes(tx))<=1232, 'transaction too large')
    result = vm.send_transaction(tx)
    failed = isinstance(result,FailedTransactionMetadata)
    meta = result.meta() if failed else result
    logs = '\n'.join(meta.logs())
    check(f'Program {ix.program_id} invoke [1]' in logs, f'{label}: did not reach program {result}')
    check(failed==refuse, f'{label}: unexpected result {result}')
    if require_cpi is not None:
        check(f'Program {require_cpi} invoke [2]' in logs,f'{label}: missing CPI {logs}')
    if verbose:
        print(f'PASS  {label} ({meta.compute_units_consumed()} CU)')
    return meta

def create(vm,payer,kp,size,owner):
    ix=create_account(dict(from_pubkey=payer.pubkey(),to_pubkey=kp.pubkey(),
        lamports=vm.minimum_balance_for_rent_exemption(size),space=size,owner=owner))
    send(vm,payer,ix,'create account',kp,verbose=False)

def set_time(vm,slot,now):
    vm.warp_to_slot(slot)
    clock=vm.get_clock()
    clock.unix_timestamp=now
    vm.set_clock(clock)

def fresh_vm():
    vm=LiteSVM().with_sigverify(True).with_transaction_history(0)
    payer=Keypair()
    vm.set_account(payer.pubkey(),Account(500_000_000,b'',SYS))
    set_time(vm,10000,2300)
    return vm,payer

def action_fixture(vm,payer,target,*,squads_loader=load,gov_loader=load):
    f=read_fixture()
    program=getkey(f,'program')
    vm.add_program(getkey(f,'squadsOwner'),squads_loader('squads'))
    vm.add_program(program,gov_loader('DecisionGov'))
    out=Keypair()
    create(vm,payer,out,144,program)
    f['output']=bytes(out.pubkey())
    f['target']=bytes(target)
    f['ixData']=b'\x01'+bytes(target)+pack('<QQ',500,20000)
    t=bytearray(f['transactionData'])
    t[159:191]=f['output']
    t[338:387]=f['ixData']
    f['transactionData']=bytes(t)
    return f

def install_squads(vm,f,executor,active=False,failed=False):
    dao=f['dao']
    owner=getkey(f,'squadsOwner')
    ms,bump=Pubkey.find_program_address([b'multisig',b'multisig',dao],owner)
    check(bytes(ms)==f['squadsData'][8:40]==f['transactionData'][8:40], 'multisig binding')
    # Model MetaDAO's two roles with a throwaway local executor.
    members=b''.join(sorted([dao+b'\x06',bytes(executor)+b'\x05']))
    msdata=sha256(b'account:Multisig').digest()[:8]+dao+dao+pack('<HIQQBBI',1,0,42,0,0,bump,2)+members+bytes(32)
    s=bytearray(f['squadsData'])
    if active:
        s[48]=1
        s[58:]=bytes(len(s)-58)
    market=bytearray(f['futarchyData'])
    if failed:
        market[52]=3
    for pk,program,data in [(ms,owner,msdata),(getkey(f,'squads'),owner,bytes(s)),
            (getkey(f,'transaction'),owner,f['transactionData']),
            (getkey(f,'futarchy'),getkey(f,'metaOwner'),bytes(market)),
            (getkey(f,'vault'),SYS,b'')]:
        vm.set_account(pk,Account(9_000_000,data,program))
    return ms

def execute(vm,payer,f,ms,executor,refuse=False,require_cpi=True):
    sq=getkey(f,'squadsOwner')
    s,t,v,e,p,adapter,mkt=[getkey(f,n) for n in ['squads','transaction','vault','ephemeral','output','program','futarchy']]
    data=sha256(b'global:vault_transaction_execute').digest()[:8]
    # Neither PDA signs the top-level transaction. Squads supplies both via invoke_signed.
    ix=Instruction(sq,data,[a(ms),a(s,'w'),a(t),a(executor.pubkey(),'s'),
        a(v,'w'),a(e),a(p,'w'),a(adapter),a(mkt),a(s),a(t)])
    before=[vm.get_account(k) for k in (ms,s,t,mkt,p)]
    meta=send(vm,payer,ix,'Squads refusal' if refuse else 'Squads execution including DecisionGov CPI',
        executor,refuse=refuse,require_cpi=adapter if require_cpi else None)
    if refuse:
        check(before==[vm.get_account(k) for k in (ms,s,t,mkt,p)],'refusal changed an account')
        return
    out=vm.get_account(p)
    check(out.owner==adapter and len(out.data)==144,'wrong receipt account')
    payload=f['ixData']
    op=payload[0]
    if op==3:
        old=before[-1].data
        check(old[4]==1 and out.data==old[:4]+bytes([2])+old[5:],'veto changed more than status')
    else:
        kind,receipt=(payload[49],payload[50:]) if op==0 else (0,bytes(32))
        value=unpack_from('<Q',payload,33)[0]
        check(PROPOSAL.unpack(out.data)==(b'GVRP',1,op,kind,0,f['dao'],7,payload[1:33],receipt,
              value,vm.get_clock().slot,0,0),'unexpected publication')
    check(vm.get_account(s).data[48]==5,'Squads status did not become Executed')
    print('PASS  Squads Approved -> Executed, decision', '#8' if op==3 else '#7',
          '144-byte receipt #7, action',op,'slot',vm.get_clock().slot)

def squads_only(*,squads_loader=load):
    vm,payer=fresh_vm()
    f=action_fixture(vm,payer,addr(INC,b'inct',public(94),ASSETS[0]),squads_loader=squads_loader)
    executor=Keypair()
    set_time(vm,12000,2800)
    ms=install_squads(vm,f,executor.pubkey(),active=True)
    print('Case 1: proposal still active')
    execute(vm,payer,f,ms,executor,refuse=True,require_cpi=False)
    print('Case 2: inconsistent FAIL fixture, adapter must refuse and roll back Squads')
    install_squads(vm,f,executor.pubkey(),failed=True)
    execute(vm,payer,f,ms,executor,refuse=True)
    print('Case 3: passed fixture with approved Squads state')
    install_squads(vm,f,executor.pubkey())
    execute(vm,payer,f,ms,executor)
    print('Case 4: second execution rejected by Squads')
    execute(vm,payer,f,ms,executor,refuse=True,require_cpi=False)

def create_vote(vm,payer,f,executor):
    """Start from a two-member DAO multisig and create the vault transaction and proposal."""
    dao=f['dao']
    owner=getkey(f,'squadsOwner')
    ms,bump=Pubkey.find_program_address([b'multisig',b'multisig',dao],owner)
    members=b''.join(sorted([dao+b'\x06',bytes(executor.pubkey())+b'\x05']))
    index=unpack_from('<Q',f['transactionData'],72)[0]
    msdata=sha256(b'account:Multisig').digest()[:8]+dao+dao+pack('<HIQQBBI',1,0,index-1,0,0,bump,2)+members+bytes(32)
    vm.set_account(ms,Account(9_000_000,msdata,owner))
    vm.set_account(getkey(f,'vault'),Account(9_000_000,b'',SYS))
    t,s=getkey(f,'transaction'),getkey(f,'squads')
    keys=b''.join(f[k] for k in ['vault','ephemeral','output','program','futarchy','squads','transaction'])
    msg=bytes([2,1,1,7])+keys+bytes([1,3,6,0,1,4,5,6,2])+pack('<H',len(f['ixData']))+f['ixData']+bytes(1)
    data=sha256(b'global:vault_transaction_create').digest()[:8]+pack('<BBI',0,1,len(msg))+msg+bytes(1)
    signers=[a(executor.pubkey(),'s'),a(payer.pubkey(),'sw'),a(SYS)]
    send(vm,payer,Instruction(owner,data,[a(ms,'w'),a(t,'w'),*signers]),'Squads creates vault transaction',executor)
    expected=bytearray(f['transactionData'])
    expected[40:72]=bytes(executor.pubkey())
    check(vm.get_account(t).data==bytes(expected),'stored transaction differs from committed message')
    data=sha256(b'global:proposal_create').digest()[:8]+pack('<QB',index,0)
    send(vm,payer,Instruction(owner,data,[a(ms),a(s,'w'),*signers]),'Squads creates active proposal',executor)
    check(vm.get_account(s).data[48]==1,'Squads proposal not active')
    return ms

def read(vm,key,tag,size,owner=INC):
    account=vm.get_account(key)
    check(account is not None and account.owner==owner and len(account.data)==size
          and account.data[:len(tag)]==tag,f'wrong {tag!r} account')
    return account.data

def mint_setup(vm,payer,cfg):
    mint=Keypair()
    create(vm,payer,mint,82,TOKEN)
    auth=addr(INC,b'incm',cfg.pubkey())
    ix=Instruction(TOKEN,bytes([20,6])+bytes(auth)+bytes(1),[a(mint.pubkey(),'w')])
    send(vm,payer,ix,'SPL Token InitializeMint2')
    data=read(vm,mint.pubkey(),pack('<I',1)+bytes(auth),82,TOKEN)
    check(data[44:50]==bytes([6,1,0,0,0,0]),'mint not initialized')
    return mint.pubkey(),auth

def setup_inc(vm,payer,cfg,f,*,consumer_loader=load):
    start_slot=vm.get_clock().slot
    vm.add_program(INC,consumer_loader('incentives_module'))
    key=cfg.pubkey()
    create(vm,payer,cfg,208,INC)
    mint,auth=mint_setup(vm,payer,cfg)
    data=pack('<B6Q',0,10000,0,10000,100,2,8)+f['program']+f['dao']
    ix=Instruction(INC,data,[a(key,'sw'),a(mint),a(auth)])
    send(vm,payer,ix,'Percolator Init',cfg)
    check(read(vm,key,b'INCB',208)[40:104]==f['program']+f['dao'],'wrong governance')
    for i,(asset,w) in enumerate(zip(ASSETS,(300,6700),strict=True)):
        target=addr(INC,b'inct',key,asset)
        data=pack('<BB32sQB',5,0,bytes(RPROG),w,i)
        metas=[a(key,'sw'),a(target,'w'),a(payer.pubkey(),'sw'),a(SYS),a(asset)]
        send(vm,payer,Instruction(INC,data,metas),f'Percolator AddFirst {w} bps',cfg)
        t=read(vm,target,b'INCT',168)
        check(t[8:72]==bytes(key)+bytes(asset) and unpack_from('<4Q',t,104)==(w,0,0,0),'bad target init')
    c=read(vm,key,b'INCG',208)
    check(unpack_from('<3Q',c,128)==(100,start_slot,2) and unpack_from('<3Q',c,184)==(2,0,7000),'bad schedule')
    if f['ixData'][0]==1:
        check(bytes(addr(INC,b'inct',key,ASSETS[0]))==f['target'],'unregistered target')

def weight_ix(payer,config,f,alternate=False):
    proposal=getkey(f,'output')
    target=addr(INC,b'inct',config,ASSETS[int(alternate)])
    mark=addr(INC,b'inca',config,proposal)
    metas=[a(config,'w'),a(proposal),a(mark,'w'),a(payer.pubkey(),'sw'),a(SYS),a(target,'w')]
    return Instruction(INC,bytes([12]),metas),mark,target

def reject(vm,payer,ix,label):
    keys=[item.pubkey for item in ix.accounts if item.pubkey!=payer.pubkey()]
    before=[vm.get_account(k) for k in keys]
    send(vm,payer,ix,label,refuse=True)
    check(before==[vm.get_account(k) for k in keys],label+' changed state')

def refuse_blank(vm,payer,config,f):
    action,mark,_=weight_ix(payer,config,f)
    reject(vm,payer,action,'op 12 refuses unpublished proposal')
    check(vm.get_account(mark) is None,'unexpected application marker')

def consume(vm,payer,config,f):
    from settlement import NOW
    action,mark,target=weight_ix(payer,config,f)
    prop=getkey(f,'output')
    before=vm.get_account(prop)
    reject(vm,payer,weight_ix(payer,config,f,True)[0],'op 12 refuses other registered target')
    check(vm.get_account(mark) is None,'marker before success')
    send(vm,payer,action,'Percolator op 12 ApplyWeight')
    check(vm.get_account(prop)==before,'consumer altered receipt')
    m=read(vm,mark,b'INCA',120)
    check(m[8:]==bytes(config)+bytes(prop)+pack('<QQ',7,12400)+bytes(payer.pubkey()),'incorrect mark')
    check(unpack_from('<Q',read(vm,config,b'INCG',208),200)[0]==7200,'weight reserve mismatch')
    check(unpack_from('<4Q',read(vm,target,b'INCT',168),104)==(300,500,22,7),'incorrect activation')
    print('PASS  proposal #7 scheduled, reserve 7200 bps, close slot 12400')
    reject(vm,payer,action,'op 12 refuses replay')
    close=Instruction(INC,bytes([7]),[a(mark,'w'),a(payer.pubkey(),'w')])
    for epoch,w in [(21,300),(22,500)]:
        set_time(vm,10000+epoch*100,NOW+40*(epoch-20))
        pool=addr(INC,b'incp',target,pack('<Q',epoch))
        ix=Instruction(INC,pack('<BQ',1,epoch),[a(config,'w'),a(target,'w'),a(pool,'w'),a(payer.pubkey(),'sw'),a(SYS)])
        send(vm,payer,ix,f'Percolator OpenPool epoch {epoch}')
        data=read(vm,pool,b'INCP',104)
        check(data[8:40]==bytes(config) and data[72:]==bytes(target),'pool reference')
        check(unpack_from('<QQ',data,40)==(epoch,w),'epoch mint cap')
        weights=unpack_from('<4Q',read(vm,target,b'INCT',168),104)
        check(weights==((300,500,22,7) if epoch==21 else (500,0,0,7)),'wrong epoch weight')
        print(f'PASS  epoch {epoch} active weight {weights[0]} bps, cap {w}')
    set_time(vm,12399,NOW+159)
    reject(vm,payer,close,'op 7 refuses early marker close')
    set_time(vm,12400,NOW+160)
    send(vm,payer,close,'op 7 closes at deadline')
    check(not vm.get_balance(mark),'marker still funded')
    reject(vm,payer,action,'op 12 refuses expired proposal after marker close')
    check(not vm.get_balance(mark) and vm.get_account(prop)==before,'expired action modified state')

def path_test(passed,with_inc=False):
    from settlement import settle
    vm,payer=fresh_vm()
    cfg=Keypair()
    target=addr(INC,b'inct',cfg.pubkey(),ASSETS[0])
    f=action_fixture(vm,payer,target)
    if with_inc:
        setup_inc(vm,payer,cfg,f)
    executor=Keypair()
    ms=create_vote(vm,payer,f,executor)
    from bootstrap import provide
    settle(vm,f,executor.pubkey(),payer,passed,run_launch=True,provide=provide,run_trades=True)
    execute(vm,payer,f,ms,executor,refuse=not passed,require_cpi=passed)
    if passed:
        execute(vm,payer,f,ms,executor,refuse=True,require_cpi=False)
        if with_inc:
            consume(vm,payer,cfg.pubkey(),f)
    else:
        check(vm.get_account(getkey(f,'output')).data==bytes(144),'failed outcome published')
        if with_inc:
            refuse_blank(vm,payer,cfg.pubkey(),f)

if __name__=='__main__':
    check(solders.__version__=='0.29.0','use solders==0.29.0')
    parser=argparse.ArgumentParser()
    parser.add_argument('--through',choices=['squads','adapter','percolator'],default='adapter')
    args=parser.parse_args()
    print('Signed offline transactions with signature verification enabled. No RPC.')
    if args.through=='squads':
        squads_only()
    else:
        for passed in (False,True):
            print('Running', 'PASS' if passed else 'FAIL', 'through',args.through)
            path_test(passed,args.through=='percolator')
