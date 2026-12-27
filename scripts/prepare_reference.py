"""Prepare the original sBPF test programs in a separate Cargo workspace."""
import argparse
import json
from pathlib import Path
import re
from subprocess import check_output

META = 'd1a147cc36d3302fc2115d77a8adae7b4fa87241'
ENGINE = 'da64be639168b496833dd4c701607a94fcb06b6c'
CRATES = ['market-controller', 'twap-program', 'subledger', 'percolator-accounting', 'genesis-vote', 'distribution']


def git(root, *args):
    return check_output(['git', '-c', 'safe.directory=' + root.as_posix(), *args], cwd=root)


def prepare(meta, engine, out):
    for root, pin in [(meta, META), (engine, ENGINE)]:
        if git(root, 'rev-parse', 'HEAD').decode().strip() != pin or git(
                root, 'status', '--porcelain', '--untracked-files=no'):
            raise ValueError('Expected a clean checkout at ' + pin)
    manifest = git(meta, 'show', 'HEAD:Cargo.toml').decode()
    manifest = re.sub('^members = .*', 'members = ' + json.dumps(CRATES), manifest, flags=re.M)
    # Upstream pins a machine-local file URL. Use the same commit checked out here.
    manifest, count = re.subn('git = "file://[^"]+", rev = "' + ENGINE + '"',
                              lambda _: 'path = ' + json.dumps(engine.as_posix(), ensure_ascii=False),
                              manifest)
    if count != 1:
        raise ValueError('Unexpected percolator-prog reference')
    out.mkdir(parents=True, exist_ok=False)
    (out/'Cargo.toml').write_text(manifest, encoding='utf8')
    (out/'Cargo.lock').write_bytes(git(engine, 'show', 'HEAD:Cargo.lock'))
    for crate in CRATES:
        # No test dependencies are needed to emit a cdylib. Copy the tracked
        # sources verbatim so local build output cannot enter the workspace.
        cfg = git(meta, 'show', f'HEAD:{crate}/Cargo.toml').decode().split('[dev-dependencies]')[0]
        (out/crate).mkdir()
        (out/crate/'Cargo.toml').write_text(cfg, encoding='utf8')
        for path in git(meta, 'ls-files', crate+'/src').decode().splitlines():
            dest = out/path
            dest.parent.mkdir(exist_ok=True, parents=True)
            dest.write_bytes(git(meta, 'show', 'HEAD:'+path))
    print('Prepared original Rust crates in', out)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('meta', type=Path)
    parser.add_argument('engine', type=Path)
    parser.add_argument('out', type=Path)
    args = parser.parse_args()
    prepare(args.meta.resolve(), args.engine.resolve(), args.out.resolve())
