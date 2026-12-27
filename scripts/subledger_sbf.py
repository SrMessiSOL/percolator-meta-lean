"""Signed local replay of the original subledger instruction subset."""
from hashlib import sha256
from struct import pack, pack_into
from bridge import Account, Instruction, Keypair, Pubkey, SYS, a, check, fresh_vm, public, send
from replay_sbf import ROOT

SUB = public(181)
MINT, MARKET, ENGINE, COIN = [public(i) for i in range(182,186)]
ASSET = pack('<Q', 73)
VERSIONS = [(160,3), (192,3), (192,5), (208,5), (216,5), (240,6), (240,8),
            (256,9), (264,10), (272,11), (312,11)]


def load_program(vm, address, name):
    data = (ROOT/'build'/(name+'.so')).read_bytes()
    vm.add_program(address, data)
    print(f'{name}.so  {len(data)} bytes  sha256={sha256(data).hexdigest()}')


def put(vm, address, data, program=SUB):
    vm.set_account(address, Account(vm.minimum_balance_for_rent_exemption(len(data)), bytes(data), program))


def pool(size, version, authority, principal=500, shares=1000, policy=0):
    seeds = [b'subledger_pool', bytes(MINT), ASSET, bytes(MARKET), bytes(ENGINE), bytes(COIN),
             bytes([policy]), bytes([1]), pack('<Q',71),pack('<Q',73),pack('<Q',74)]
    key, bump = Pubkey.find_program_address(seeds[:version], SUB)
    data = bytearray(size)
    data[:48] = b'SUBPOOL1' + bytes(MINT) + ASSET
    pack_into('<QBBB',data,80,principal,policy,bump,1)
    data[96:160] = bytes(MARKET) + bytes(ENGINE)
    if size >= 192:
        data[160:192] = bytes(authority)
    if size >= 208:
        data[192:208] = shares.to_bytes(16, 'little')
    if size >= 240:
        data[208:240] = bytes(COIN)
    for off, val in ((240,144),(248,71),(256,73),(264,74)):
        if size >= off+8:
            pack_into('<Q',data,off,val)
    return key,data


def position(size, pool_key, owner):
    data = bytearray(size)
    data[:72] = b'SUBPOS01' + bytes(pool_key) + bytes(owner)
    pack_into('<Q', data,72,500)
    if size >= 104:
        pack_into('<Q',data,89,101)
    if size >= 120:
        data[99:104] = bytes([91,3,4,1,7])
        data[104:120] = (2**114+400).to_bytes(16,'little')
    if size > 120:
        data[120:] = bytes([251])*(size-120)
    return data


def assertions(vm,payer,auth):
    count = 0

    def attempt(key, data, tag, ok, owner=SUB, suffix=b'', extra=False):
        nonlocal count
        put(vm,key,data,owner)
        before = vm.get_account(key)
        metas = [a(key)] + ([a(MINT)] if extra else [])
        ix = Instruction(SUB,bytes([tag])+suffix,metas)
        send(vm,payer,ix,'principal assertion',refuse=not ok,verbose=False)
        check(vm.get_account(key)==before,'assertion changed pool')
        count += 1
    for size, version in VERSIONS:
        for policy in (0,1):
            for principal,shares in [(0,0),(1,0),(1,2**127),(0,1)]:
                key, data = pool(size,version,auth,principal,shares,policy)
                attempt(key,data,10,not principal and (policy==1 or size<208 or shares==0))
                attempt(key,data,11,principal!=0 and policy==0 and (size<208 or shares!=0))
        key, data = pool(size,version,auth)
        attempt(public(193),data,11,False)
        data[89] ^= 1
        attempt(key,data,11,False)
    key,data = pool(272,11,auth)
    for idx, val in [(0,0),(88,2),(90,2),(248,14),(256,20),(264,82)]:
        changed = data.copy()
        changed[idx] = val
        attempt(key,changed,11,False)
    for size in (0,95,96,159,161,191,193,207,209,217,239,241,255,257,263,265,271):
        attempt(key,data[:size],11,False)
    attempt(key,data,11,False,owner=SYS)
    attempt(key,data,11,False,suffix=bytes(1))
    attempt(key,data,11,False,extra=True)
    attempt(key,data,12,False)
    print(f'PASS  {count} signed assertions, all seven canonical pool seed schemes and both claims policies')


def locks(vm, payer, auth, holder):
    key,data = pool(272,11,auth.pubkey())
    put(vm,key,data)
    pos = public(187)
    count = 0

    def attempt(raw, expected, authority=auth, owner=holder, sign_auth=True, sign_owner=True,
                writable=True, extra=False):
        nonlocal count
        metas = [a(authority.pubkey(),'s' if sign_auth else ''), a(key),
                 a(pos,'w' if writable else ''),a(owner.pubkey(),'s' if sign_owner else '')]
        if extra:
            metas.append(a(MINT))
        ix = Instruction(SUB,raw,metas)
        signers = ([authority] if sign_auth else []) + ([owner] if sign_owner and owner!=authority else [])
        before = vm.get_account(pos)
        p = vm.get_account(key)
        send(vm,payer,ix,'position lock',*signers,refuse=expected is None,verbose=False)
        check(vm.get_account(key)==p,'lock changed the pool')
        after = vm.get_account(pos)
        if expected is None:
            check(after==before,'refused lock changed position')
        else:
            check(after.data==bytes(expected) and after.owner==SUB and after.lamports==before.lamports,
                  'wrong accepted position bytes')
        count += 1

    for size in (96,104,120,128):
        buf = position(size,key,holder.pubkey())
        if size<120:
            off = 89 if size==96 else 98
            buf[off:] = bytes([221])*(size-off)
        put(vm,pos,buf)
        for lock in (1,1,0):
            wanted = position(size,key,holder.pubkey())
            if size>=104:
                wanted[97] = lock
            attempt(bytes([6,lock]),wanted,extra=lock==0)
    valid = position(120,key,holder.pubkey())
    for raw in (b'',bytes([6]),bytes([6,2]),bytes([6,1,0]),bytes([5,1])):
        attempt(raw,None)
    lock = bytes([6,1])
    for opts in [dict(sign_owner=False),dict(sign_auth=False),dict(owner=Keypair()),
                 dict(authority=Keypair()),dict(writable=False)]:
        attempt(lock,None,**opts)
    for off in [0,8,40,88,97,98]:
        bad = valid.copy()
        bad[off] ^= 255
        put(vm,pos,bad)
        attempt(lock,None)
    for size in [0,95,97,103,105,119]:
        put(vm,pos,valid[:size])
        attempt(lock,None)
    put(vm,pos,valid,SYS)
    attempt(lock,None)
    put(vm,pos,valid)
    for offset in (128,160):
        bad = data.copy()
        bad[offset:offset+32] = bytes(32)
        put(vm,key,bad)
        attempt(lock,None)
    put(vm,key,data)
    terminal = valid.copy()
    terminal[98] = 1
    put(vm,pos,terminal)
    attempt(lock,None)
    terminal[88] = 1
    terminal[72:80] = bytes(8)
    put(vm,pos,terminal)
    terminal[97] = 1
    attempt(lock,terminal)
    same = position(120,key,auth.pubkey())
    put(vm,pos,same)
    same[97] = 1
    attempt(lock,same,owner=auth)
    print(f'PASS  {count} lock cases, signed by owner and authority, byte-exact writes and rejection rollback')
    print('PASS  legacy 96-byte position accepts the instruction but stores no vote lock')


if __name__ == '__main__':
    bank,payer = fresh_vm()
    load_program(bank,SUB,'Subledger')
    auth,holder = Keypair(),Keypair()
    assertions(bank,payer,auth.pubkey())
    locks(bank,payer,auth,holder)
