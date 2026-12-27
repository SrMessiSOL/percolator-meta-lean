/*
 * Minimal local check. Only requests .olean artifacts, never a native linker.
 * Usage: node scripts/test.mjs [path-to-preexisting-pinned-lean-svm]
 */
import { execFileSync } from 'node:child_process'
import { mkdirSync, existsSync } from 'node:fs'
import { resolve } from 'node:path'
import { fileURLToPath } from 'node:url'

const project=fileURLToPath(new URL('../',import.meta.url))
const pin='f2dc7945dbd2af8a30c18a4a1fa6e33911d49995'
const svm=resolve(process.argv[2] || resolve(project,'.lake/packages/lean-svm'))
const build=resolve(project,'build/test')
const env={...process.env,LEAN_PATH:build,LEAN_NUM_THREADS:process.env.LEAN_NUM_THREADS || '2'}
const path=svm.replaceAll('\\','/')
function run(bin,args,cwd=project,quiet=false) {
  return execFileSync(bin,args,{cwd,env,encoding:'utf8',stdio:quiet?'pipe':'inherit'})
}
const git=(args,quiet=false)=>run('git',['-c','safe.directory='+path,...args],svm,quiet)
if(!run('lean',['--version'],project,true).includes('version 4.36.0,')) throw Error('Use the pinned Lean 4.36.0 toolchain')
if(!existsSync(svm) && !process.argv[2]) {
  mkdirSync(svm,{recursive:true})
  git(['init','--quiet'])
  git(['fetch','--depth=1','https://github.com/aeyakovenko/lean-svm.git',pin])
  git(['checkout','--quiet','--detach','FETCH_HEAD'])
}
if (git(['rev-parse','HEAD'],true).trim()!==pin || git(['status','--porcelain','--untracked-files=no'],true).trim())
  throw Error('Expected clean, pinned lean-svm checkout')
console.log('lean-svm '+pin)
for(const d of ['LeanSVM','DecisionGov','Percolator']) mkdirSync(resolve(build,d),{recursive:true})
for (const m of ['Types','Sha256','Keccak256','Blake3','Ed25519','Runtime','Input','CPI','Math']) {
  const n='LeanSVM/'+m
  run('lean',['-o',resolve(build,n+'.olean'),n+'.lean'],svm)
  console.log('OK  '+n)
}
for(const m of ['Policy','Wire','Schedule','Bootstrap','Genesis','TopUp','Distribution','Election','Strategy','Escrow','Insured','Insurance','Receipt','NoWinner','AccountKeys','Identities','Adapter','Fixture','Replay','Accounting','Subledger','MetaWire','LegacyDistribution','LegacyVote','LegacyBallot','PoolMath','AccountWire','Controller','Setup','Rewards','Twap','V16','BidBook','Auction',
  'SubledgerWire','PoolFlow','ControllerWire','RewardWire','TwapWire','BookWire','BookExecution','PoolExit','TwapCustody','SubledgerProgram','MarketProgram','InitProbeProgram',
  'InsurancePar','InsuranceShares','InsurancePoolProgram','TwapProgram','InsuranceSetup','InsuranceCustody','InsuranceProgram','Percolator/GovernanceModule','']) {
  const n=m.includes('/') ? m : m ? 'DecisionGov/'+m : 'DecisionGov'
  run('lean',['-DwarningAsError=true','-o',resolve(build,n+'.olean'),n+'.lean'])
  console.log('OK  '+n)
}
run('lean',['-DwarningAsError=true','--run','Run.lean'])
run('lean',['-DwarningAsError=true','--run','GenesisDemo.lean'])
for(const suite of ['DistributionTests.lean','ElectionTests.lean','StrategyTests.lean','InsuranceTests.lean','ReceiptTests.lean','NoWinnerTests.lean','AccountingTests.lean','SubledgerTests.lean','MetaWireTests.lean','LegacyDistributionTests.lean','LegacyVoteTests.lean','LegacyBallotTests.lean','PoolMathTests.lean','AccountWireTests.lean','ControllerTests.lean','SetupTests.lean','RewardTests.lean','TwapTests.lean','V16Tests.lean','BidBookTests.lean','AuctionTests.lean',
  'SubledgerWireTests.lean','PoolFlowTests.lean','ControllerWireTests.lean','RewardWireTests.lean','TwapWireTests.lean','BookWireTests.lean','BookExecutionTests.lean','PoolExitTests.lean','TwapCustodyTests.lean']) {
  run('lean',['-DwarningAsError=true',suite])
  console.log('OK  '+suite)
}
run('lean',['-DwarningAsError=true','--run','GovernanceTests.lean'])
run('lean',['-DwarningAsError=true','--run','GenesisElectionDemo.lean'])
run('lean',['-DwarningAsError=true','Proofs.lean'])
