"""Generate the signed runtime tag inventory from the pinned Rust commit."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
from subprocess import check_output

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'RUNTIME_COVERAGE.md'
PIN = 'd1a147cc36d3302fc2115d77a8adae7b4fa87241'
UPSTREAM = 'https://github.com/aeyakovenko/percolator-meta'

# A reviewed mapping is required. One successful signed reference comparison is
# enough for inclusion. Pure codecs, other protocols and refusal-only cases do
# not qualify. Evidence names are (binary, test script, report, report markers).
MARKET = ('Market', 'compare_programs', 'compare-programs', 'PASS  market_v16 3 matching records')
LOCKS = ('Subledger', 'compare_programs', 'compare-programs', 'PASS  subledger_sbf 265 matching records')
SETTERS = ('Twap', 'compare_programs', 'compare-programs', 'PASS  twap_sbf 75 matching records')
POOL = ('InsurancePool', 'insurance_v16', 'insurance-v16',
        'PASS  continuous: 7 matching Lean and Rust records, refused 0')
HANDOFF = ('InsurancePool', 'insurance_custody', 'insurance-custody',
           'PASS  custody policy 0: 22 matching Lean and Rust records')
RETURN = ('Twap', *HANDOFF[1:])
CONFIG = ('Twap', 'twap_authorities', 'twap-authorities',
          'Comparing Rust and Lean.', 'PASS  InitConfig accept', 'PASS  InitConfig matrix,')
POLICY = ('Twap', 'twap_policy', 'twap-policy', 'Twap.so  ')
DIST = ('Distribution', 'distribution_lifecycle', 'distribution-lifecycle')
TESTED = {
    ('distribution', 0): ('Distribution.Impl.Create.initConfig',
                          (*DIST, 'PASS  Distribution InitConfig (tag 0) Rust/Lean')),
    ('distribution', 1): ('Distribution.Impl.Create.createProposal',
                          (*DIST, 'PASS  Distribution CreateProposal (tag 1) Rust/Lean')),
    ('distribution', 2): ('Distribution.Impl.Allocation.appendEntries',
                          (*DIST, 'PASS  Distribution AppendEntries (tag 2) Rust/Lean')),
    ('distribution', 3): ('Distribution.Impl.Allocation.sealWinner',
                          (*DIST, 'PASS  Distribution SealWinner (tag 3) Rust/Lean')),
    ('distribution', 4): ('Distribution.Impl.Payout.claim',
                          (*DIST, 'PASS  Distribution Claim (tag 4) Rust/Lean')),
    ('distribution', 5): ('Distribution.Impl.Payout.burnUnclaimed',
                          (*DIST, 'PASS  Distribution BurnUnclaimed (tag 5) Rust/Lean')),
    ('genesis-vote', 0): ('GenesisCreate.initConfig', ('GenesisVote', 'genesis_lifecycle',
                          'genesis-lifecycle', 'PASS  Genesis InitConfig (tag 0) Rust/Lean')),
    ('genesis-vote', 2): ('GenesisCreate.registerProposal', ('GenesisVote', 'genesis_lifecycle',
                          'genesis-lifecycle', 'PASS  Genesis RegisterProposal (tag 2) Rust/Lean')),
    ('genesis-vote', 3): ('GenesisBallot.vote', ('GenesisVote', 'genesis_lifecycle',
                          'genesis-lifecycle', 'PASS  Genesis Vote (tag 3) Rust/Lean')),
    ('genesis-vote', 4): ('GenesisTrigger.trigger', ('GenesisVote', 'genesis_lifecycle',
                          'genesis-lifecycle', 'PASS  Genesis Trigger (tag 4) Rust/Lean')),
    ('genesis-vote', 5): ('GenesisVote.assertExecuted', ('GenesisVote', 'genesis_assertions',
                          'genesis-assertions', 'PASS  Genesis AssertExecuted (tag 5) Rust/Lean')),
    ('genesis-vote', 6): ('GenesisVote.assertBootstrapEnded', ('GenesisVote', 'genesis_assertions',
                          'genesis-assertions', 'PASS  Genesis AssertBootstrapEnded (tag 6) Rust/Lean')),
    ('genesis-vote', 7): ('GenesisRetire.retireTerminalBallot', ('GenesisVote', 'genesis_lifecycle',
                          'genesis-lifecycle', 'PASS  Genesis RetireTerminalBallot (tag 7) Rust/Lean',
                          'including Rust Subledger CPI to Genesis Vote for terminal retirement')),
    ('market-controller', 1): ('MarketProgram.dispatch', MARKET),
    ('subledger', 3): ('InsuranceSetup.init', POOL),
    ('subledger', 4): ('InsurancePoolProgram.flow', POOL),
    ('subledger', 5): ('InsurancePoolProgram.flow', POOL),
    ('subledger', 6): ('SubledgerProgram.setVoteLock', LOCKS),
    ('subledger', 7): ('InsuranceSetup.accept', POOL),
    ('subledger', 8): ('InsuranceCustody.transfer', HANDOFF),
    ('subledger', 10): ('SubledgerProgram.assertPrincipal', LOCKS),
    ('subledger', 11): ('SubledgerProgram.assertPrincipal', LOCKS),
    ('subledger', 13): ('InsurancePoolProgram.flow', POOL),
    ('twap-program', 0): ('TwapProgram.initConfig', CONFIG),
    ('twap-program', 2): ('TwapProgram.reconfigure', SETTERS),
    ('twap-program', 4): ('TwapProgram.setReservedFloor', SETTERS),
    ('twap-program', 5): ('TwapProgram.initBook', ('Twap', 'twap_book_init', 'twap-book-init',
                                                 'PASS  TWAP InitBook (tag 5) Rust/Lean')),
    ('twap-program', 6): ('TwapProgram.changeBook', SETTERS),
    ('twap-program', 10): ('TwapProgram.setCoinSink', (*POLICY, 'PASS  TWAP SetCoinSink (tag 10)')),
    ('twap-program', 12): ('TwapProgram.changeBook', SETTERS),
    ('twap-program', 14): ('TwapProgram.setEconomics', (*POLICY, 'PASS  TWAP SetEconomics (tag 14)')),
    ('twap-program', 15): ('TwapProgram.accept', RETURN),
    ('twap-program', 16): ('TwapProgram.recover', RETURN),
}


def inventory(repo):
    """Read immutable git objects. The six pinned entrypoints all match *tag."""
    def git(*args):
        return check_output(['git', '-c', f'safe.directory={repo.as_posix()}', *args],
                            cwd=repo, encoding='utf8')

    entries = git('grep', '-l', '-F', 'solana_program::entrypoint!(', PIN, '--', '*.rs')
    tags = {}
    for ref in entries.splitlines():
        path = ref.split(':', 1)[1]
        crate = path.split('/')[0]
        text = git('show', ref)
        constants = dict(re.findall(r'\bconst (IX_\w+): u8 = (\d+);', text))
        start = text.index('match *tag {', text.index('pub fn process_instruction'))
        stop = text.index('_ => Err(ProgramError::InvalidInstructionData)', start)
        arms = list(re.finditer(r'^\s*(IX_\w+) =>', text[start:stop], re.M))
        if len(arms) != text[start:stop].count('=>') or not arms:
            raise ValueError(f'Unrecognized dispatch in {path}')
        for arm in arms:
            name = arm[1]
            key = (crate, int(constants[name]))
            if key in tags:
                raise ValueError(f'Duplicate instruction {key}')
            line = text.count('\n', 0, start + arm.start(1)) + 1
            tags[key] = f'[`{name}`]({UPSTREAM}/blob/{PIN}/{path}#L{line})'
    if TESTED.keys() - tags.keys():
        raise ValueError('Evidence refers to an unknown Rust instruction')
    return tags


def evidence(key):
    handler, (binary, script, report, *markers) = TESTED[key]
    module, function = handler.rsplit('.', 1)
    prefix = 'dispatch/' if key[0] in ('genesis-vote', 'distribution') else ''
    src = f"{prefix}DecisionGov/{module.replace('.', '/')}.lean"
    test = f'scripts/{script}.py'
    log = f'results/{report}.txt'
    elf = f'build/{binary}.so'
    if not all((ROOT / p).is_file() for p in (src, test, log, elf)):
        return None
    code = (ROOT / src).read_text(encoding='utf8')
    result = (ROOT / log).read_text(encoding='utf8')
    if not re.search(rf'\bdef {function}\b', code) or not all(m in result for m in markers):
        return None
    links = ''
    if key[0] == 'distribution':
        audit = src.replace('/Impl/', '/Audit/')
        proofs = src.replace('/Impl/', '/Proofs/')
        if not all((ROOT / path).is_file() for path in (audit, proofs)):
            return None
        data = (ROOT / elf).read_bytes()
        if f'{binary}.so  {len(data)} bytes  sha256={sha256(data).hexdigest()}' not in result:
            return None
        if not re.search(re.escape(markers[0]) + r' \d+ signed cases, [1-9]\d* accepted,', result):
            return None
        links = f' · [Promises]({audit}) · [Proofs]({proofs})'
    return f'[`{handler}`]({src}) | [{binary}.so]({elf}) | [Test]({test}) · [Result]({log}){links}'


def render(tags):
    mapped = {}
    for key in TESTED:
        proof = evidence(key)
        if proof:
            mapped[key] = proof
        else:
            print(f'Excluded {key} until handler and signed evidence are available')
    n, d = len(mapped), len(tags)
    lines = [
        '# Signed instruction coverage', '',
        f'**{n} of {d} Rust instruction tags ({n/d:.1%})** have a signed Lean and Rust comparison '
        'in local LiteSVM banks. Each tag counts once per program, regardless of how many cases ran. '
        'This measures the breadth of testing. It does not measure overall completion or establish '
        'equivalence for all inputs.', '',
        f'The denominator comes from the six program entrypoints in '
        f'[percolator-meta at `{PIN[:12]}`]({UPSTREAM}/tree/{PIN}). '
        'It excludes unused numbers, library helpers and instructions sent to the external v16 engine. '
        'The [function inventory](PORTING.md) and the [Percolator Lean governance adapter](INTEGRATION.md) '
        'use different units and are tracked separately.', '',
        '| Rust program | Compared | Tags with signed comparisons | Other active tags |',
        '|---|---:|---|---|',
    ]
    for crate in sorted({name for name, _ in tags}):
        ids = sorted(t for c, t in tags if c == crate)
        yes = [str(t) for t in ids if (crate, t) in mapped]
        no = [str(t) for t in ids if (crate, t) not in mapped]
        lines.append(f'| [{crate}](port/{crate}.md) | {len(yes)}/{len(ids)} | '
                     f'{", ".join(yes) or "None"} | {", ".join(no) or "None"} |')
    lines.extend([
        '', '## Executed paths', '',
        'Each row requires at least one accepted transaction reaching that Lean handler. '
        'The paired replay checks the result and selected accounts against the original Rust program. '
        'Some handlers run through a signed cross-program invocation. A rejection alone does not count.', '',
        '| Program | Tag | Rust dispatch | Lean handler | Binary | Evidence |',
        '|---|---:|---|---|---|---|',
    ])
    for key in sorted(mapped):
        lines.append(f'| {key[0]} | {key[1]} | {tags[key]} | {mapped[key]} |')
    lines.extend([
        '', '## Limits and reproduction', '',
        'The [runtime tests](RUNTIME.md) use disposable keys and a simulated clock. '
        'Subledger is split across two binaries. Insurance tests cover one live asset with '
        'restricted account layouts. The [loss and surplus cases](results/insurance-loss.txt) '
        'inject market changes between signed instructions. Custody tests keep the Rust v16 engine. '
        'The replays do not compare numeric Solana error codes or prove deployment readiness.', '',
        'The [generator](scripts/runtime_coverage.py) reads the pinned Git objects, checks the reviewed '
        'mapping for Lean definitions and linked files, and looks for comparison results in saved logs. '
        'Run the linked tests to refresh the evidence. With the original repository in `build/original`, '
        'verify this table with the command below. Omit `--check` to regenerate it.', '',
        '```sh', 'python -Bs scripts/runtime_coverage.py build/original --check', '```', '',
    ])
    return '\n'.join(lines)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('original', type=Path, help='Git checkout containing the pinned Rust revision')
    cli.add_argument('--check', action='store_true', help='fail if the generated Markdown differs')
    args = cli.parse_args()
    page = render(inventory(args.original.resolve()))
    if args.check:
        if not OUT.is_file() or OUT.read_text(encoding='utf8') != page:
            raise SystemExit('RUNTIME_COVERAGE.md is stale')
    else:
        OUT.write_text(page, encoding='utf8', newline='\n')
    print(page.splitlines()[2])
