#!/usr/bin/env python3
"""Count complete local source files, including comments and blank lines."""
import argparse
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DIST = ROOT / 'dispatch/DecisionGov/Distribution'
REPORT = ROOT / 'results/distribution-surface.txt'
GOV = ROOT / 'dispatch/Percolator'


def source(name):
    key = Path(*name.split('.')).with_suffix('.lean')
    local = ROOT / 'dispatch' / key
    return local if local.exists() else ROOT / key


def closure(entry):
    seen = set()
    queue = [entry]
    while queue:
        path = queue.pop()
        if path in seen:
            continue
        seen.add(path)
        for module in re.findall(r'^(?:public\s+)?import\s+((?:DecisionGov|Percolator)\.[\w.]+)',
                                 path.read_text(encoding='utf8'), re.MULTILINE):
            local = source(module)
            # Percolator also hosts the pinned upstream layout and generated consumer contract.
            if module.startswith('Percolator.') and not local.is_relative_to(ROOT / 'dispatch'):
                continue
            queue.append(local)
    return seen


def report(governance=False):
    name = 'Governance' if governance else 'Distribution'
    runtime = closure(GOV / 'GovernanceModule.lean' if governance else DIST / 'Program.lean')
    audit = set((GOV / 'DecisionAudit' if governance else DIST / 'Audit').rglob('*.lean'))
    proof_dir = GOV / 'DecisionTheorems' if governance else DIST / 'Proofs'
    proofs = set(proof_dir.rglob('*.lean'))
    if runtime & (audit | proofs):
        raise SystemExit('Runtime imports a promise or proof')
    reviewed = closure(proof_dir / 'All.lean')
    if not (audit | proofs) <= reviewed:
        raise SystemExit(f'{name} proof build omits an audit or proof module')
    linked = reviewed - runtime - audit - proofs
    if any(closure(path) & proofs for path in audit):
        raise SystemExit('A promise imports its proof')
    out = [f'{name} | complete local Lean files including comments and blank lines',
           'Upstream Lean and LeanSVM dependencies excluded.', '']
    if governance:
        out[1] = 'Excludes upstream Lean, LeanSVM, Percolator layout and generated consumer contract.'

    def count(label, files):
        total = 0
        for path in sorted(files):
            size = len(path.read_text(encoding='utf8').splitlines())
            out.append(f'{size:5d}  {path.relative_to(ROOT).as_posix()}')
            total += size
        out.extend([f'{total:5d}  {label}', ''])
        return total

    impl = count('Implementation including shared imports', runtime)
    specs = count('Promises', audit)
    if governance:
        out.extend([f'{impl+specs:5d}  Implementation and decision promises', ''])
        count('Existing history model, handler lemmas and proofs, counted separately', linked)
        count('Decision proofs, witnesses and axiom gate, counted separately', proofs)
        return '\n'.join(out)
    links = count('Extra local implementation checked by cross-program proofs', linked)
    out.extend([f'{impl+specs+links:5d}  Implementation and promises including dependencies', ''])
    count('Machine-checked proofs and axiom gate, counted separately', proofs)
    return '\n'.join(out)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    check = parser.parse_args().check
    for gov, path in [(False, REPORT), (True, ROOT / 'results/governance-surface.txt')]:
        text = report(gov)
        if check:
            if path.read_text(encoding='utf8') != text:
                raise SystemExit('Run scripts/audit_surface.py to update the checked-in counts')
        else:
            path.write_text(text, encoding='utf8', newline='\n')
        print(text, end='')
