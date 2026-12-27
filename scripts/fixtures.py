"""Prepare verified local test files from the public MetaDAO GitHub repo.

Does not contact Solana. Omitting --download checks already prepared files.
"""
import argparse
from hashlib import sha256
from pathlib import Path
from urllib.request import urlopen

BASE = 'https://raw.githubusercontent.com/metaDAOproject/programs/2671486a2ee34f11c7e55c0b2042c7185c7ed27f/'
FILES = {
    'squads.so': ('tests/fixtures/squads_multisig.so','dec8d3e0fae58c7c8f2416e5f67c25e673f047afd6dd2bba4a47e0b29a01d34c'),
    'futarchy.so': ('verifiable-builds/futarchy.so','085fd650747e7c1a0dc15f3d455f60edf165ed08faab744b2b99efe99960497a'),
    'conditional_vault.so': ('verifiable-builds/conditional_vault.so','56ea40c49b55972dd30f58ae37b632cc76db0e529218f4adb3ab7b45a407492a')
}

def main():
    cli=argparse.ArgumentParser()
    cli.add_argument('--download',action='store_true')
    args=cli.parse_args()
    build=Path(__file__).resolve().parents[1]/'build'
    build.mkdir(exist_ok=True)
    for dest,(source,want) in FILES.items():
        path=build/dest
        missing=not path.exists()
        if missing and not args.download:
            raise FileNotFoundError(f'{path} missing. Run with --download or obtain {BASE+source}')
        if missing:
            with urlopen(BASE+source,timeout=60) as response:
                data=response.read(8000000)
        else:
            data=path.read_bytes()
        actual=sha256(data).hexdigest()
        if actual!=want:
            raise ValueError(f'{dest} expected {want}, got {actual}')
        if missing:
            with path.open('xb') as target:
                target.write(data)
        print(dest, len(data), 'bytes, verified',actual)

if __name__=='__main__':
    main()
