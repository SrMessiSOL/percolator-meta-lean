import fs from 'node:fs'
import {execFileSync} from 'node:child_process'
import path from 'node:path'
import {fileURLToPath} from 'node:url'
import assert from 'node:assert/strict'

const project=fileURLToPath(new URL('../',import.meta.url))
const build=path.join(project,'build')
const raw=execFileSync('lean',['-DwarningAsError=true','--run','GenesisDemo.lean','--grid'],
  {cwd:project,encoding:'utf8',env:{...process.env,LEAN_PATH:path.join(build,'test')}})
const rows=raw.trim().split(/\r?\n/).map(r=>r.split(',').map(Number))
let n=0
for (const floor of [1000,3000,5000]) {
  for(let coin=0;coin<=100000;coin+=5000){
    for(let cash=0;cash<=20000;cash+=500){
      const quote=Math.min(coin/10,cash,10000)
      assert.deepEqual(rows[n++],[10*quote,quote,5*quote,quote/2,Math.max(0,20*floor-coin),
        Math.max(0,2*floor-cash),Number(quote>0),Number(quote>=2*floor)])
    }
  }
}
assert.equal(n,rows.length)
const template=fs.readFileSync(path.join(project,'scripts/explorer.html'),'utf8')
assert.equal(template.split('__LEAN_DATA__').length,2)
const html=template.replace('__LEAN_DATA__',JSON.stringify(rows))
fs.writeFileSync(path.join(build,'Genesis-Lab.html'),html)
console.log('PASS  '+n+' Lean results vs independent calculations. Wrote build/Genesis-Lab.html')
