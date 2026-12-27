"""Re-run offline checks and retain fresh, human-readable per-test evidence."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'results'
OUT.mkdir(exist_ok=True)
def verify(name,command):
    print('Running',name,flush=True)
    env={**os.environ,'PYTHONUTF8':'1','LEAN_PATH':str(ROOT/'build'/'test')}
    result=subprocess.run(command,cwd=ROOT,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                          encoding='utf-8',errors='replace')
    if result.returncode:
        print(result.stdout[-2300:])
        raise SystemExit(result.returncode)
    if result.stdout:
        (OUT/(name+'.txt')).write_text(result.stdout,encoding='utf-8',newline='\n')
    print('PASS',name,flush=True)

if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('--with-lean',action='store_true')
    cli.add_argument('--with-percolator',action='store_true')
    cli.add_argument('--with-devnet-snapshot',action='store_true',
                     help='replay the three saved, verified devnet programs offline')
    args=cli.parse_args()
    if args.with_devnet_snapshot and not args.with_lean:
        cli.error('--with-devnet-snapshot requires --with-lean for the election trace')
    if args.with_lean:
        verify('proofs',['lean','-DwarningAsError=true','Proofs.lean'])
        verify('replay',['lean','-DwarningAsError=true','--run','Run.lean'])
        verify('first-deposit',['lean','-DwarningAsError=true','--run','GenesisDemo.lean'])
        for suite in ('DistributionTests', 'ElectionTests', 'StrategyTests', 'InsuranceTests', 'ReceiptTests',
                      'NoWinnerTests', 'MetaWireTests', 'LegacyDistributionTests', 'LegacyVoteTests',
                      'LegacyBallotTests', 'PoolMathTests', 'AccountWireTests',
                      'SetupTests', 'ControllerTests', 'AccountingTests',
                      'SubledgerTests', 'RewardTests', 'TwapTests', 'V16Tests', 'BidBookTests', 'AuctionTests',
                      'SubledgerWireTests', 'PoolFlowTests', 'ControllerWireTests', 'RewardWireTests',
                      'TwapWireTests', 'BookWireTests', 'BookExecutionTests', 'PoolExitTests',
                      'TwapCustodyTests'):
            verify(suite,['lean','-DwarningAsError=true',suite+'.lean'])
        verify('governance-fixtures',['lean','-DwarningAsError=true','--run','GovernanceTests.lean'])
        verify('genesis-election',['lean','-DwarningAsError=true','--run','GenesisElectionDemo.lean'])
        trace = ROOT/'build'/'genesis-trace.json'
        verify('distribution-spl',[sys.executable,'-Bs','scripts/distribution_spl.py',str(trace)])
        (OUT/'genesis-trace.json').write_bytes(trace.read_bytes())
    for name,file,params in [
        ('fixtures','fixtures',[]),('direct','replay_sbf',[]),('first-lp','bootstrap',[]),
        ('dao','create_dao',[]),('genesis','genesis_flow',[]),
        ('insurance-bank','insurance_bank',[]),('devnet-checks','devnet_checks',[]),
        ('signed-squads','bridge',['--through','squads']),
        ('signed-markets','bridge',['--through','adapter'])]:
        verify(name,[sys.executable,'-Bs','scripts/'+file+'.py',*params])
    if args.with_lean:
        verify('genesis-handoff',[sys.executable,'-Bs','scripts/genesis_handoff.py',str(trace)])
        verify('escrow-and-dao',[sys.executable,'-Bs','scripts/escrow_dao.py',str(trace)])
        verify('escrow-tie',[sys.executable,'-Bs','scripts/escrow_tie.py',str(trace)])
        verify('insured-genesis',[sys.executable,'-Bs','scripts/escrow_dao.py',str(trace),'--insured'])
        if args.with_devnet_snapshot:
            verify('devnet-replay',[sys.executable,'-Bs','scripts/escrow_dao.py',str(trace),
                                    '--insured','--devnet-snapshot'])
    if args.with_percolator:
        verify('signed-percolator',[sys.executable,'-Bs','scripts/bridge.py','--through','percolator'])
        verify('governance',[sys.executable,'-Bs','scripts/governance.py'])
        for name in ('subledger','twap','market'):
            verify(name+'-sbf',[sys.executable,'-Bs','scripts/'+name+'_sbf.py'])
