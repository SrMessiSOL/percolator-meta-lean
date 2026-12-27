"""Original TWAP setters called via real Squads v4 vault signatures in LiteSVM.

Launch and trade on two fresh decision markets to accept or reject a floor
change. Additional independent banks use a one-member test multisig for
focused checks. All initial configs, books and multisigs are fixtures.
"""
from contextlib import redirect_stdout
from io import StringIO
from struct import pack
from bootstrap import provide
from bridge import (Account, Instruction, Keypair, Pubkey, SYS, a, addr, check, fresh_vm,
                    getkey, load, public, read_fixture, send)
from dao_liquidity import queue
from settlement import disc, settle
from subledger_sbf import load_program,put

TWAP, CONFIG, BOOK = [public(i) for i in (194,195,196)]
MAX = 2**128-1
PACKED = 1234 + 5678*10000 + 9999*100000000


def le(n, width=16):
    return n.to_bytes(width, 'little')


def context(traded):
    vm,payer = fresh_vm()
    f = read_fixture()
    sq,dao,vault = [getkey(f,k) for k in ('squadsOwner','dao','vault')]
    check(str(sq)=='SQDS4ep65T869zMMBKyuUq6aD6EgTu8psMjkvj52pCf','wrong Squads')
    executor = Keypair()
    ms,bump = Pubkey.find_program_address([b'multisig',b'multisig',bytes(dao)],sq)
    check(addr(sq,b'multisig',ms,b'vault',bytes(1))==vault,'wrong treasury')
    members = [bytes(executor.pubkey()) + bytes([5 if traded else 7])]
    if traded:
        members.append(bytes(dao)+bytes([6]))
    account = (disc('account:Multisig')+bytes(dao)*2+pack('<HIQQBBI',1,0,41,0,0,bump,len(members))
               + b''.join(sorted(members))+bytes(32))
    put(vm,ms,account,sq)
    vm.set_account(vault,Account(9000000,b'',SYS))
    vm.add_program(sq,load('squads'))
    load_program(vm,TWAP,'Twap')
    return vm,payer,TWAP,sq,dao,ms,vault,executor,f


def config(ms,size=272):
    raw = bytearray(size)
    raw[:8] = b'TWAPCFG1'
    raw[104:136] = bytes(ms)
    raw[168:170] = le(6000,2)
    raw[173:189] = le(MAX)
    raw[189:191] = le(2000,2)
    offset = {232:225,264:257}.get(size,267)
    raw[offset:offset+5] = le(PACKED,5)
    if size<272:
        raw[-2:] = b'XX'
    return raw


def book():
    raw = bytearray(5996)
    raw[:40] = b'TWAPBOK1'+bytes(CONFIG)
    raw[284:292] = le(20,8)
    return raw


def proposal(ctx, index, data, with_book, passed=None):
    vm,payer,_,sq,_,ms,vault,executor,f = ctx
    keys = [a(vault,'s'),a(CONFIG,'' if with_book else 'w')]
    if with_book:
        keys.append(a(BOOK,'w'))
    # Include the program account among Squads' remaining readonly keys.
    keys.append(a(TWAP))
    key,run = queue(ctx,executor,index,vault,Instruction(TWAP,data,keys))
    if passed is not None:
        check(key==getkey(f,'squads'),'wrong proposal')
        settle(vm,f,executor.pubkey(),payer,passed,run_launch=True,provide=provide,run_trades=True)
    else:
        vote = Instruction(sq,disc('global:proposal_approve')+bytes(1),
                           [a(ms),a(executor.pubkey(),'sw'),a(key,'w')])
        send(vm,payer,vote,'test member approves',executor,verbose=False)
    status = vm.get_account(key).data[48]
    # This two-member fixture remains active after the DAO votes against.
    # settle() also checks the recorded rejection and the Futarchy outcome.
    check(status==(1 if passed is False else 3),'wrong Squads vote status')
    return key,run


def execute(ctx, index, data, expected, with_book=False, passed=None):
    vm,payer,_,_,_,_,_,executor,_ = ctx
    proposal_key,run = proposal(ctx,index,data,with_book,passed)
    watched = (CONFIG,BOOK,proposal_key)
    prev = [vm.get_account(k) for k in watched]
    send(vm,payer,run,'Squads executes TWAP' if expected is not None else 'execution refused',
         executor,refuse=expected is None,require_cpi=None if passed is False else TWAP)
    after = [vm.get_account(k) for k in watched]
    if expected is None:
        check(after == prev,'failed action changed accounts or consumed a proposal')
        return
    ix = int(with_book)
    check(after[ix].data == bytes(expected) and after[ix].lamports == prev[ix].lamports
          and after[ix].owner==TWAP,'unexpected TWAP writes')
    check(after[1-ix]==prev[1-ix] and after[2].data[48]==5,'unexpected other account or status')
    send(vm,payer,run,'replay blocked',executor,refuse=True,verbose=False)
    check([vm.get_account(k) for k in watched]==after,'replay changed state')


def traded_floor(passed):
    ctx = context(True)
    vm,_,_,_,_,ms,*_ = ctx
    buf = config(ms)
    put(vm,CONFIG,buf,TWAP)
    put(vm,BOOK,book(),TWAP)
    value = le(2**80+1500)
    buf[173:189] = value
    execute(ctx,42,bytes([4])+value,buf if passed else None,passed=passed)
    print('PASS  eight signed swaps -> MetaDAO -> Squads -> TWAP',
          'floor applied' if passed else 'floor unchanged after rejection')


def focused():
    ctx = context(False)
    vm,payer,_,_,_,ms,*_ = ctx
    seq = 41

    def case(data,expected=None,with_book=False):
        nonlocal seq
        seq += 1
        execute(ctx,seq,data,expected,with_book)

    put(vm,BOOK,book(),TWAP)
    for size in (232,264,272,280):
        c = config(ms,size)
        put(vm,CONFIG,c,TWAP)
        case(bytes([2])+le(8001,2))
        case(bytes([2])+le(65535,2))
        c[168:170] = le(8000,2)
        off = {232:225,264:257}.get(size,267)
        c[off:off+5] = le(PACKED%100000000,5)
        if size<272:
            c[-2:] = bytes(2)
        case(bytes([2])+le(8000,2),c)
        floor = 2**64-1
        c[173:189] = le(floor)
        case(bytes([4])+le(floor),c)
        c[173:189] = le(floor+1)
        case(bytes([4])+le(floor+1),c)
        case(bytes([4])+le(floor+1),c)
        case(bytes([4])+le(floor))
        case(bytes([4])+le(MAX))
    b = book()
    rates = le(2**119)+le(2**98)
    b[200:232] = rates
    case(bytes([6])+rates,b,True)
    case(bytes([6])+le(1)+le(0),None,True)
    case(bytes([12])+le(21,8),None,True)
    b[284:292] = le(12,8)
    case(bytes([12])+le(12,8),b,True)
    case(bytes([12])+le(13,8),None,True)
    for bad in [b'',bytes([4]),bytes([2,1,2,3]),bytes([3,0]),bytes([6])+bytes(32)]:
        case(bad)
    for off,change in [(0,b'Z'),(104,bytes(32)),(265,bytes([3])),(266,bytes([2])),(267,le(10**12,5))]:
        raw = config(ms)
        raw[off:off+len(change)] = change
        put(vm,CONFIG,raw,TWAP)
        case(bytes([4])+le(0))
    for owner,raw in [(TWAP,config(ms)[:200]),(TWAP,config(ms)[:263]),(SYS,config(ms))]:
        put(vm,CONFIG,raw,owner)
        case(bytes([4])+le(1))
    put(vm,CONFIG,config(ms),TWAP)
    for owner,raw in [(TWAP,b[:-1]),(TWAP,b[:8]+bytes(32)+b[40:]),(SYS,b)]:
        put(vm,BOOK,raw,owner)
        case(bytes([12])+le(0,8),None,True)
    orig = vm.get_account(CONFIG)
    send(vm,payer,Instruction(TWAP,bytes([4])+le(1),[a(payer.pubkey(),'s'),a(CONFIG,'w')]),
         'ordinary signer refused',refuse=True)
    check(vm.get_account(CONFIG)==orig,'caller changed config')
    return seq-41


if __name__ == '__main__':
    for outcome in (True,False):
        traded_floor(outcome)
    with redirect_stdout(StringIO()):
        total = focused()
    print(f'PASS  {total} Squads proposals covering tags 2, 4, 6 and 12, plus an ordinary signer refusal')
