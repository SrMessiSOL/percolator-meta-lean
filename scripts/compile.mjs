/* Run after scripts/test.mjs, using the same checkout. Does not invoke a linker or a wallet. */
import fs from 'node:fs'
import path from 'node:path'
import { spawn, execFileSync } from 'node:child_process'
import { fileURLToPath } from 'node:url'
const project = fileURLToPath(new URL('../',import.meta.url))
const args = process.argv.slice(2)
const escrow = args.includes('--escrow')
const root = path.resolve(args.find(a => a !== '--escrow') || path.resolve(project,'.lake/packages/lean-svm'))
const build = path.resolve(project,'build/test')
const pin = 'f2dc7945dbd2af8a30c18a4a1fa6e33911d49995'
const git = args => execFileSync('git',['-c','safe.directory='+root.replaceAll('\\','/'),...args],
  {cwd:root,encoding:'utf8'}).trim()
if(git(['rev-parse','HEAD'])!==pin || git(['status','--porcelain','--untracked-files=no']))
  throw Error('Expected lean-svm '+pin+' with no changes')
const nodes = new Map()
function visit(name) {
  if(nodes.has(name))return
  const file=name.split('.').join('/')
  const src=fs.readFileSync(path.join(root,file+'.lean'),'utf8')
  const deps=[...src.matchAll(/^(?:public\s+)?import\s+(LeanSVM\.[\w.]+)/gm)].map(m=>m[1])
  const target=path.join(build,file+'.olean')
  const isReady= fs.existsSync(target) && fs.statSync(target).size>0
  nodes.set(name,{file, target, deps, state:isReady?'done':'todo'})
  deps.forEach(visit)
}
visit('LeanSVM.Compiler.Driver')
const output = path.resolve(project, escrow ? 'build/GenesisEscrow.so' : 'build/DecisionGov.so')
const launch=(args,cwd)=>new Promise((resolve,reject)=>{
  const sub=spawn('lean',args,{cwd,stdio:'inherit',env:{...process.env, LEAN_PATH:build, LEAN_NUM_THREADS:'2'}})
  sub.on('error',reject)
  sub.on('exit',(n,sig)=>n===0?resolve():reject(Error('lean '+args.at(-1)+' exited '+(sig||n))))
})
const running=new Set()
const list=[...nodes.values()]
let done=list.filter(n=>n.state==='done').length
console.log('LeanSVM modules',nodes.size,'cached',done)
while(done<list.length) {
  const available=list.filter(n=>n.state==='todo'&&n.deps.every(d=>nodes.get(d).state==='done'))
  for (const n of available.slice(0,1-running.size)){
    const stat=fs.statfsSync(project)
    if(stat.bsize*stat.bavail < 650000000)throw Error('Not enough disk space to continue this local build')
    n.state='running'
    fs.mkdirSync(path.dirname(n.target),{recursive:true})
    const job=launch(['-o',n.target,n.file+'.lean'],root).then(()=>{
      running.delete(job); n.state='done'
      console.log(++done, '/', nodes.size, n.file)
    })
    running.add(job)
  }
  if(!running.size)throw Error('Unresolved imports')
  await Promise.race(running)
}
await launch(['--run',escrow ? 'scripts/emit-escrow.lean' : 'scripts/emit.lean'],project)
const elf=fs.readFileSync(output)
if(!elf.subarray(0,4).equals(Buffer.from([127,69,76,70])) || elf.readUInt32LE(48)!==3)
  throw Error('Expected ELF for sBPF v3')
