/** Offline compatibility check against the actual pinned Percolator tree. */
import { execFileSync } from 'node:child_process'
import { resolve } from 'node:path'
import assert from 'node:assert/strict'
const repo = resolve(process.argv[2] || '../percolator-lean')
const current = process.argv.includes('--dispatch')
const rev = current ? '26b0e06d26e6dd5a732229a7dab22d486603645c' : '8504f03c9fceba94c1f2bf6dcb0d2b74b3236329'
const read = file => execFileSync('git',
  ['-c','safe.directory='+repo.replaceAll('\\','/'),'show',rev+':Percolator/'+file+'.lean'],
  {cwd:repo,encoding:'utf8'})
const layout = read('Governance/Impl/Layout')
const proposal = layout.split('svm_struct GovProposal where')[1].split('\n\n')[0]
const fields = Object.fromEntries([...proposal.matchAll(/(\w+)\s*:\s*(\w+)\s*@\s*(\d+)/g)]
  .map(([,name,kind,off])=>[name,[kind,Number(off)]]))
assert.deepEqual(fields,{
  magic:['u32',0],passed:['u8',4],actionKind:['u8',5],targetKind:['u8',6],
  realm:['pubkey',8],proposalId:['u64',40],targetKey:['pubkey',48],
  receiptProgram:['pubkey',80],newValue:['u64',112],votingEndSlot:['u64',120],
  snapshotSupply:['u64',128],yesVotes:['u64',136]
})
const spec = read('Incentives/Impl/Veto')
assert.match(spec,/exactSize := some 144, tag := some \(0, 0x50525647\)/)
const apply = read('Incentives/Impl/ApplyWeight')
for(const name of ['realm','passed','actionKind','targetKey','proposalId','votingEndSlot','newValue'])
  assert.ok(apply.includes('GovProposal.q.'+name+' prop'), name)
assert.ok(apply.includes('IncentiveConfig.q.govProgram cfg'))
assert.ok(apply.includes('GovProposal.q.actionKind prop) == 1'))
assert.ok(apply.includes('GovProposal.q.passed prop) == 1'))
for (const [name, kind] of [['AddTarget',0],['ApplyWeight',1],['ApplyRate',2]]) {
  const consumer=read('Incentives/Impl/'+name)
  for (const field of ['realm','proposalId','votingEndSlot','newValue'])
    assert.ok(consumer.includes('GovProposal.q.'+field+' prop'),name+' '+field)
  assert.ok(consumer.includes('IncentiveConfig.q.govProgram cfg'))
  assert.ok(consumer.includes('GovProposal.q.actionKind prop) == '+kind))
  assert.ok(consumer.includes('GovProposal.q.passed prop) == 1'))
  assert.ok(spec.includes('GovProposal.q.actionKind prop) == '+kind))
}
assert.equal(spec.split('GovProposal.q.passed prop) == 2').length-1,3)
if (current) assert.match(read('GovernanceModule'),/def dispatch \(input : Ptr\) : SolanaM Unit/)
else assert.match(read('GovernanceModule'),/def entrypoint \(input : Ptr\) \(s : SvmState\) : UInt64 × SvmState/)
console.log('PASS  upstream '+rev+' / 12 GovProposal fields, 144 bytes, 3 actions, 3 veto consumers')
