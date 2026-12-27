"""Signed Genesis Vote attestations on identical, preloaded LiteSVM accounts.

Only the Genesis Vote ELF differs between banks. Compare success or program
rejection and the complete input accounts. No RPC, deposits or live keys.
"""
import argparse
from pathlib import Path
from struct import pack

from solders.transaction_status import (InstructionErrorCustom, InstructionErrorFieldless as Err,
                                        TransactionErrorInstructionError)

from bridge import (Account, FailedTransactionMetadata, Instruction, Keypair, LiteSVM,
                    Pubkey, ROOT, SYS, Transaction, a, check, public)
from insurance_v16 import SUB, VOTE, read, u64

MINT, POOL, DIST, OTHER = map(public, range(81, 85))
START, DELAY = 101, 10_000
END = START + DELAY
CONFIG_SEEDS = [b'gv_config', bytes(MINT), bytes(POOL), u64(DELAY), u64(START)]
CONFIG, BUMP = Pubkey.find_program_address(CONFIG_SEEDS, VOTE)
NAMES = {5: 'AssertExecuted', 6: 'AssertBootstrapEnded'}


def alternate(seeds):
    """A valid address and bump distinct from the canonical pair."""
    _, canonical = Pubkey.find_program_address(seeds, VOTE)
    for bump in range(canonical - 1, -1, -1):
        try:
            return Pubkey.create_program_address([*seeds, bytes([bump])], VOTE), bump
        except Exception as exc:
            if type(exc).__name__ != 'PubkeyError':
                raise
    raise AssertionError('missing alternate PDA fixture')


def replay(binaries, profile):
    payer = Keypair()
    banks = {}
    for name, binary in binaries.items():
        vm = LiteSVM().with_sigverify(True).with_transaction_history(0)
        vm.add_program(VOTE, binary)
        vm.set_account(payer.pubkey(), Account(1_000_000_000, b'', SYS))
        banks[name] = vm

    def case(label, ok=False, *, config=CONFIG, bump=BUMP, cfg_size=264,
             cfg_owner=VOTE, cfg_edit=None, flags=(1, 0), end=END, slot=END,
             start=START, delay=DELAY, pool=POOL, sub=SUB,
             key=None, owner=None, prop_size=112, prop_edit=None, pool_data=b'',
             writable=False, shape=None, ix=None):
        label = f'{NAMES[tag]} {label}'
        raw = bytearray(max(264, cfg_size))
        raw[:40] = b'GVCONFG1' + bytes(MINT)
        raw[104:168] = bytes(sub) + bytes(pool)
        raw[232:259] = pack('<BQQQBB', bump, end, delay, start, *flags)
        if cfg_edit is not None:
            raw[cfg_edit] ^= 1
        if tag == 5:
            proposal = bytearray(max(112, prop_size))
            proposal[:72] = b'GVPROPV1' + bytes(config) + bytes(DIST)
            proposal[96] = 1
            if prop_edit:
                offset, value = prop_edit
                proposal[offset] = value
            default, _ = Pubkey.find_program_address([b'gv_proposal', bytes(config), bytes(DIST)], VOTE)
            second = bytes(proposal[:prop_size])
            default_owner = VOTE
        else:
            default, second, default_owner = pool, pool_data, sub

        other = key if key is not None else default
        accounts = {
            config: Account(10_000_000, bytes(raw[:cfg_size]), cfg_owner),
            other: Account(10_000_000, second, owner if owner is not None else default_owner),
        }
        keys = list(accounts)
        if shape == 'missing':
            keys.pop()
        elif shape == 'extra':
            accounts[OTHER] = Account(10_000_000, b'', SYS)
            keys.append(OTHER)
        elif shape == 'duplicate':
            keys[1] = config
        elif shape == 'swapped':
            keys.reverse()
        metas = [a(k, 'w' if writable else '') for k in keys]
        instruction = Instruction(VOTE, bytes([tag]) if ix is None else ix, metas)
        blockhash = next(iter(banks.values())).latest_blockhash()
        tx = Transaction.new_signed_with_payer([instruction], payer.pubkey(), [payer], blockhash)
        check(tx.verify_with_results() == [True], label + ' signature')
        for name, vm in banks.items():
            context = f'{name} {label}'
            vm.warp_to_slot(slot)
            for k, account in accounts.items():
                vm.set_account(k, account)
            result = vm.send_transaction(tx)
            failed = isinstance(result, FailedTransactionMetadata)
            logs = (result.meta() if failed else result).logs()
            check(f'Program {VOTE} invoke [1]' in logs, f'{context} did not reach program {result}')
            check(not any(' invoke [2]' in line for line in logs), context + ' unexpected CPI')
            if failed:
                error = result.err()
                check(isinstance(error, TransactionErrorInstructionError) and
                      (isinstance(error.err, InstructionErrorCustom) or error.err in (
                          Err.InvalidInstructionData, Err.InvalidAccountData, Err.IllegalOwner,
                          Err.InvalidSeeds, Err.InvalidArgument, Err.NotEnoughAccountKeys,
                          Err.IncorrectProgramId, Err.InvalidAccountOwner, Err.AccountDataTooSmall)),
                      f'{context} unexpected runtime fault {error}')
            check((not failed) == ok, f'{context} unexpected outcome {result}')
            check({k: vm.get_account(k) for k in accounts} == accounts, context + ' account mutation')
        rows.append(ok)

    alt, alt_bump = alternate(CONFIG_SEEDS)
    start, delay = (1 << 40) + 7, (1 << 38) + 3
    pool = public(86)
    second_config, second_bump = Pubkey.find_program_address(
        [b'gv_config', bytes(MINT), bytes(pool), u64(delay), u64(start)], VOTE)
    for tag, name in NAMES.items():
        rows = []
        case('read-only accounts', True)
        case('writable accounts', True, writable=True)
        case('independent pool, high slots', True, config=second_config, bump=second_bump,
             pool=pool, sub=OTHER, start=start, delay=delay, end=start+delay, slot=start+delay)
        case('missing opcode', ix=b'')
        case('trailing data', ix=bytes([tag, 0]))
        for shape in ('missing', 'extra', 'duplicate', 'swapped'):
            case(shape, shape=shape)
        case('config owner', cfg_owner=OTHER)
        case('config key', config=OTHER)
        case('stored bump', bump=BUMP ^ 1)
        case('alternate config and matching bump', config=alt, bump=alt_bump)
        for size in (0, 232, 240, 248, 263, 265):
            case(f'config length {size}', size >= 264, cfg_size=size)
        for offset in (7, 8, 39, 136, 167, 241, 248, 249, 256):
            case(f'config discriminator or seed {offset}', cfg_edit=offset)
        for flags in ((0, 0), (0, 1), (1, 1), (2, 0), (0, 2), (255, 0), (0, 255)):
            case(f'config flags {flags}', sum(flags) <= 1, flags=flags)
        case('unused padding', True, cfg_edit=263)
        case('second owner', owner=OTHER)
        case('second key', key=OTHER)
        if tag == 5:
            case('execution ignores clock', True, slot=END-1)
            for size in (0, 104, 111, 113):
                case(f'proposal length {size}', size >= 112, prop_size=size)
            for offset in (7, 8, 39, 40, 71):
                case(f'proposal discriminator or key {offset}', prop_edit=(offset, 0))
            for value in (0, 2, 255):
                case(f'executed {value}', prop_edit=(96, value))
            case('unused proposal padding', True, prop_edit=(111, 255))
            proposal, _ = alternate([b'gv_proposal', bytes(CONFIG), bytes(DIST)])
            case('other proposal bump', key=proposal)
        else:
            case('one slot before', slot=END-1)
            case('one slot after', True, slot=END+1)
            case('zero end', True, end=0)
            case('late end', end=(1 << 63) + END)
            case('maximum end', end=2**64-1)
            case('pool owner differs from config', cfg_edit=135)
            case('pool bytes ignored', True, pool_data=b'not a serialized pool')
        print(f'PASS  Genesis {name} (tag {tag}) {profile} {len(rows)} signed cases, '
              f'{sum(rows)} accepted, {len(rows)-sum(rows)} rejected, all input accounts unchanged')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('directory', nargs='?', type=Path, help='directory containing genesis_vote_program.so')
    cli.add_argument('--lean', type=Path, default=ROOT/'build'/'GenesisVote.so')
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument('--lean-only', action='store_true')
    mode.add_argument('--reference-only', action='store_true')
    args = cli.parse_args()
    programs = {}
    if not args.lean_only:
        if args.directory is None:
            cli.error('Rust ELF directory required unless --lean-only is set')
        programs['Rust'] = read(args.directory/'genesis_vote_program.so')
    if not args.reference_only:
        programs['Lean'] = read(args.lean)
    replay(programs, '/'.join(programs))
