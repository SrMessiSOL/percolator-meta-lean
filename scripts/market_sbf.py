"""Signed controller InitMarket call to a local test callee, not a v16 market."""
from struct import pack
from bridge import Keypair, Pubkey, SYS, Instruction, a, addr, check, fresh_vm, public, send
from subledger_sbf import load_program, put

CONTROLLER = Pubkey.from_string('3ueoyr1JepT2DvPxh8LrhdJZ6YsL2sT9Sm7y3TfNyfi9')
TARGET,MINT,GOV = [public(i) for i in (198,199,200)]


def run():
    vm,payer = fresh_vm()
    load_program(vm,CONTROLLER,'Market')
    load_program(vm,TARGET,'InitProbe')
    market = Keypair()
    key = market.pubkey()
    retired = addr(CONTROLLER,b'retired-market',TARGET,key)
    payload = bytes([1,0])+pack('<Q',54)
    put(vm,key,bytes(80),TARGET)
    put(vm,MINT,bytes(82),SYS)

    def call(label, ok=False, data=payload, gov=GOV, admin=None, marker=retired,
             signed=True, extra=False, writable=True, cpi=False, callee=TARGET):
        actual = addr(CONTROLLER,b'market-controller',gov,key,callee)
        roles = [a(payer.pubkey(),'sw'),a(gov),a(admin or actual),
                 a(key,('s' if signed else '')+('w' if writable else '')),
                 a(MINT),a(callee),a(marker)]
        if extra:
            roles.append(a(GOV))
        ix = Instruction(CONTROLLER,data,roles)
        old = [vm.get_account(k) for k in (key,marker,MINT)]
        meta = send(vm,payer,ix,label,*([market] if signed else []),refuse=not ok,
                    require_cpi=callee if cpi else None)
        new = [vm.get_account(k) for k in (key,marker,MINT)]
        if ok:
            check(new[0].data == bytes(actual)+bytes(MINT)+data[2:]+pack('<Q',1),
                  'callee did not receive exact PDA, mint or data')
            check(new[0].owner==TARGET and new[0].lamports==old[0].lamports and new[1:]==old[1:],
                  'unexpected write')
        else:
            check(new==old,'failure did not roll back')
            if not cpi:
                check(not any(f'Program {callee} invoke [2]' in line for line in meta.logs()),
                      'invalid outer call reached callee')

    call('payer and market signatures, controller signs CPI',True,cpi=True)
    call('governance aliases payer',True,data=bytes([1,0])+pack('<Q',71),gov=payer.pubkey(),cpi=True)
    call('callee rejects after writing, market unchanged',data=bytes([1,0])+bytes(8),cpi=True)
    call('missing market signature',signed=False)
    call('readonly market',writable=False)
    call('wrong controller PDA',admin=public(201))
    call('wrong retirement address',marker=public(202))
    call('wrong owner program',callee=public(203))
    call('unknown controller tag',data=bytes([0,0]))
    call('unknown nested tag',data=bytes([1,1]))
    call('missing nested tag',data=bytes([1]))
    call('extra meta',extra=True)
    put(vm,key,bytes(80),CONTROLLER)
    call('market owned by different program')
    put(vm,key,bytes(80),TARGET)
    for label,program,raw in [
        ('bad retirement marker owner',TARGET,b''),
        ('malformed retirement marker',CONTROLLER,bytes(72)),
        ('retired market cannot reopen',CONTROLLER,b'MKTRET01'+bytes(TARGET)+bytes(key))]:
        put(vm,retired,raw,program)
        call(label)
    print('PASS  InitMarket controller CPI, 2 accepted and 14 rejected. Test callee only.')


if __name__ == '__main__':
    run()
