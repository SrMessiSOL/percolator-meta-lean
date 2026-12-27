"""Prepare source-preserving checks of the pinned market controller."""
import re
from pathlib import Path
from struct import pack

from solders.pubkey import Pubkey

from parity import source_functions


def csv(data):
    return ','.join(map(str, bytes(data))) or '-'


def key(n):
    return bytes([n]) * 32


def wire_inputs():
    """Untrusted proxy payloads with boundary lengths, values and roles."""
    yield b'', 100, 25, 1
    for tag in range(256):
        yield bytes([tag]), 100, 25, 1
    for tag, width in [(34, 156), (35, 35), (38, 17), (40, 148),
                       (51, 7), (55, 9), (62, 19), (69, 19)]:
        for i in [0, 1, 255, 256, 40001, 65535]:
            buf = bytearray(width + 1)
            buf[0] = tag
            offset = 2 if tag == 40 else 1
            buf[offset:offset + 2] = pack('<H', i)
            if tag == 34:
                buf[19] = i & 255
            if tag == 40:
                buf[20:84] = key(9) * 2
            for size in [width - 1, width, width + 1]:
                yield buf[:size], 100, 25, 1
            if tag in (40, 51):
                for off in ([1, 20, 51, 52, 83] if tag == 40 else [3, 4, 5, 6]):
                    for value in [1, 2, 255]:
                        changed = buf[:width]
                        changed[off] = value
                        yield changed, 100, 25, 1
    values = [0, 1, 255, 256, 2**63, 2**64 - 1]
    for current in values:
        for requested in values:
            yield bytes([55]) + pack('<Q', requested), current, 0, 0
            for delay in values:
                for next_delay in values:
                    yield bytes([38]) + pack('<QQ', requested, next_delay), 0, current, delay


def build_controller_reference(repo, out, names):
    source = 'market-controller/src/lib.rs'
    raw = (repo / source).read_text(encoding='utf8')
    lines = raw.splitlines()
    bodies = {name: '\n'.join(lines[start-1:end])
              for path, start, end, name, test in source_functions(repo)
              if path == source and not test and name in names}
    if set(bodies) != names:
        raise ValueError('missing pinned controller body')
    pid = Pubkey.from_string(re.search(r'declare_id!\("(.*?)"\)', raw)[1])
    ids = {name: Pubkey.from_string(address) for name, address in re.findall(
        r'const (\w+): Pubkey =\s*solana_program::pubkey!\("(.*?)"\);', raw)}
    constants = re.findall(r'^(?:pub )?const \w+: (?!Pubkey\b).*?;$', raw, re.M)
    constants += [f'const {name}: Pubkey = Pubkey([{csv(address)}]);' for name, address in ids.items()]
    constants.append(f'fn id() -> Pubkey {{ Pubkey([{csv(pid)}]) }}')
    (out / 'controller_bodies.rs').write_text('\n'.join(constants + list(bodies.values())), encoding='utf8')

    queries = {}
    cases = []

    def address(program, *seeds, create=False):
        addr, bump = Pubkey.find_program_address(list(seeds), program)
        if create:
            seeds += (bytes([bump]),)
            if Pubkey.create_program_address(list(seeds), program) != addr:
                raise ValueError('create and find disagree')
        # Separate each seed, program and syscall. A different order or seed
        # boundary does not match the lookup, even for concatenated byte twins.
        query = ';'.join(['create' if create else 'find', csv(program), *map(csv, seeds)])
        queries[query] = (addr, bump)
        return bytes(addr), bump

    def case(*items):
        cases.append('\t'.join(str(i) if isinstance(i, (str, int)) else csv(i) for i in items))

    for payload, fee, stale, delay in wire_inputs():
        case('wire', payload, fee, stale, delay)

    for n in [1, 19, 128, 250]:
        g, m, p = key(n), key(n+1), key(n+2)
        controller, _ = address(pid, b'market-controller', g, m, p)
        marker, _ = address(pid, b'retired-market', p, m)
        case('controller', g, m, p)
        for i in [0, 1, 255, 256, 40001, 65535]:
            address(pid, b'shutdown-insurance', controller, pack('<H', i))
            for generation in [0, 1, 255, 256, 2**32 + 19, 2**64 - 1]:
                address(pid, b'asset-generation', m, pack('<H', i), pack('<Q', generation))
                case('asset', controller, m, i, generation)
        data = b'MKTRET01' + p + m
        for addr, owner, blob in [(marker, key(0), b''), (marker, key(0), data),
                                  (marker, pid, data), (marker, pid, b''), (marker, pid, data[:-1]),
                                  (marker, pid, data + b'x'), (marker, g, data), (g, pid, data),
                                  (marker, pid, b'X' + data[1:]), (marker, pid, data[:8] + m + p)]:
            case('marker', addr, owner, blob, p, m)

    market, perc, mint, ms = key(2), key(3), key(4), key(5)
    twap, sub = ids['TWAP_PROGRAM_ID'], ids['SUBLEDGER_PROGRAM_ID']
    gov, _ = address(ids['SQUADS_PROGRAM_ID'], b'multisig', ms, b'vault', b'\0')
    cfg, cfg_bump = address(twap, b'twap_config', market, ms, mint, perc, create=True)
    admin, admin_bump = address(twap, b'market-0-twap', cfg, create=True)
    vault, _ = address(Pubkey.from_bytes(perc), b'vault', market)
    token = Pubkey.from_string('TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA')
    ata, _ = address(ids['ASSOCIATED_TOKEN_PROGRAM_ID'], vault, bytes(token), mint)
    limits = [pack('<Q', x) for x in [7, 83, 1000]]
    pool, pool_bump = address(sub, b'subledger_pool', mint, bytes(8), market, perc,
                              key(8), b'\0', b'\0', *limits, create=True)

    def custody(addr, owner, data, role):
        case('custody', gov, market, perc, addr, owner, data, role, role, role)

    config = bytearray(272)
    config[:136] = b'TWAPCFG1' + mint + market + perc + ms
    config[171:173] = bytes([cfg_bump, admin_bump])
    config[225:266] = pool + pack('<Q', 70) + b'\1'
    ledger = bytearray(272)
    ledger[:40] = b'SUBPOOL1' + mint
    ledger[48:80] = ata
    ledger[89] = pool_bump
    ledger[96:160] = market + perc
    ledger[208:240] = key(8)
    ledger[248:] = b''.join(limits)
    for addr, owner, data, role, fields in [
            (cfg, twap, config, admin, [0, 40, 72, 170, 265]),
            (pool, sub, ledger, pool, [0, 40, 48, 88, 90, 96, 128])]:
        custody(addr, owner, data, role)
        custody(addr, owner, data + b'x', role)
        custody(addr, owner, data[:271], role)
        custody(addr, key(70), data, role)
        custody(key(71), owner, data, role)
        for off in fields:
            changed = data.copy()
            changed[off] ^= 1
            custody(addr, owner, changed, role)
        for i in range(3):
            roles = [role] * 3
            roles[i] = key(13)
            case('custody', gov, market, perc, addr, owner, data, *roles)
    for mode in [0, 1, 2, 3]:
        for bound in [key(0), pool]:
            for principal in [0, 1, 2**64 - 1]:
                config[225:266] = bound + pack('<QB', principal, mode)
                custody(cfg, twap, config, admin)
    (out / 'controller_cases.tsv').write_text('\n'.join(cases) + '\n', encoding='utf8')
    (out / 'controller_addresses.tsv').write_text(
        ''.join(f'{q}\t{csv(a)}\t{b}\n' for q, (a, b) in queries.items()), encoding='utf8')
    driver = out / 'controller_reference.rs'
    driver.write_text(Path(__file__).with_name(driver.name).read_text(encoding='utf8')
                      .replace('TOKEN_KEY_BYTES', csv(token)), encoding='utf8')
    return driver
