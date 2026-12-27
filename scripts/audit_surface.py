#!/usr/bin/env python3
"""Count complete local source files, including comments and blank lines."""
import argparse
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DIST = ROOT / 'dispatch/DecisionGov/Distribution'
REPORT = ROOT / 'results/distribution-surface.txt'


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
        for module in re.findall(r'^(?:public\s+)?import\s+(DecisionGov\.[\w.]+)',
                                 path.read_text(encoding='utf8'), re.MULTILINE):
            queue.append(source(module))
    return seen


def report():
    runtime = closure(DIST / 'Program.lean')
    audit = set((DIST / 'Audit').rglob('*.lean'))
    proofs = set((DIST / 'Proofs').rglob('*.lean'))
    if runtime & (audit | proofs):
        raise SystemExit('Runtime imports a promise or proof')
    reviewed = closure(DIST / 'Proofs/All.lean')
    if not (audit | proofs) <= reviewed:
        raise SystemExit('Distribution proof build omits an audit or proof module')
    linked = reviewed - runtime - audit - proofs
    if any(closure(path) & proofs for path in audit):
        raise SystemExit('A promise imports its proof')
    out = ['Distribution | complete local Lean files including comments and blank lines',
           'Upstream Lean and LeanSVM dependencies excluded.', '']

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
    links = count('Extra local implementation checked by cross-program proofs', linked)
    out.extend([f'{impl+specs+links:5d}  Implementation and promises including dependencies', ''])
    count('Machine-checked proofs and axiom gate, counted separately', proofs)
    return '\n'.join(out)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    text = report()
    if parser.parse_args().check:
        if REPORT.read_text(encoding='utf8') != text:
            raise SystemExit('Run scripts/audit_surface.py to update the checked-in counts')
    else:
        REPORT.write_text(text, encoding='utf8', newline='\n')
    print(text, end='')
