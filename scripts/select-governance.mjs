/** Assemble an isolated Percolator runtime with the decision-market producer.
 * Reads the pinned git objects. No files in the upstream checkout are changed.
 */
import './check-layout.mjs'
import assert from 'node:assert/strict'
import {execFileSync} from 'node:child_process'
import {createHash} from 'node:crypto'
import {mkdirSync, readFileSync, writeFileSync} from 'node:fs'
import {resolve, join} from 'node:path'
import {fileURLToPath} from 'node:url'

const upstream=resolve(process.argv[2] || '../percolator-lean')
const revision='8504f03c9fceba94c1f2bf6dcb0d2b74b3236329'
const build=fileURLToPath(new URL('../build/',import.meta.url))
const dir=join(build,'decision-profile')
const pinned=JSON.parse(execFileSync('git',['-c','safe.directory='+upstream.replaceAll('\\','/'),
  'show',revision+':programs.json'],{cwd:upstream,encoding:'utf8'}))
const name='Percolator.GovernanceModule.entrypoint'
const original=pinned.find(x=>x.entry===name)
assert.equal(original.file,'governance_module.so')
assert.equal(original.sha256,'da073b6a2eca7450dcec56e30634d30258cb7f1ea5e3c436a8e5a55d8d504c26')
const files=['governance_module.so','incentives_module.so','insurance_module.so','percolator.so']
const assembled=files.map(file=>{
  const p=pinned.find(x=>x.file===file)
  const bytes=readFileSync(join(build,p===original?'DecisionGov.so':file))
  const sha256=createHash('sha256').update(bytes).digest('hex')
  if(p===original) {
    assert.equal(sha256,'1f03a788fe06ad102c9d5923ed0bbe62f1e7751defba2783445bf3a7cdb2aa6d')
    assert.equal(bytes.readUInt32LE(48),3)
  } else {
    assert.equal(sha256,p.sha256)
    assert.equal(bytes.length,p.size)
  }
  return [{entry:p.entry,file,size:bytes.length,sha256},bytes]
})
mkdirSync(dir,{recursive:true})
for(const [p,bytes] of assembled) writeFileSync(join(dir,p.file),bytes)
writeFileSync(join(dir,'programs.json'),JSON.stringify(assembled.map(([p])=>p),null,2)+'\n')
console.log('PASS  isolated profile with DecisionGov, original Incentives, Core and Insurance')
