// Local clean-source build, separate from the upstream worktrees.
const fs=require('node:fs'),path=require('node:path')
const {spawn,execFileSync}=require('node:child_process')
const base=path.resolve(__dirname,'..')
const dispatch=process.argv.includes('--dispatch')
const genesisLP=process.argv.includes('--genesis-lp')
const current=dispatch || genesisLP
const cache=path.join(base,'build',current?'dispatch-cache':'test')
const [rootArg,svmArg]=process.argv.slice(2).filter(arg=>!genesisLP || !arg.startsWith('--'))
const root=path.resolve(rootArg||path.join(base,'..',genesisLP?'percolator-dispatch':'upstream'))
const svm=path.resolve(svmArg||path.join(base,'..',genesisLP?'svm-dispatch':'lean-svm'))
const check=(cwd,ref)=>{
  const git=(args)=>execFileSync('git',['-c','safe.directory='+cwd.replaceAll('\\','/'),...args],{cwd,encoding:'utf8'}).trim()
  if(git(['rev-parse','HEAD'])!==ref||git(['status','--porcelain','--untracked-files=no']))throw Error('wrong pin or changes: '+cwd)
}
check(root,current?'26b0e06d26e6dd5a732229a7dab22d486603645c':'8504f03c9fceba94c1f2bf6dcb0d2b74b3236329')
check(svm,current?'dea58dfc7b09bc3f39b1624c7b47a2e7fb626cc5':'f2dc7945dbd2af8a30c18a4a1fa6e33911d49995')
const mods=new Map()
// Isolate the consumer's definitions from the proof graph of the original
// producer. Never load both GovernanceModule implementations in one environment.
const contractRoot=path.join(base,'build','dispatch-contract')
function contract() {
  const source=fs.readFileSync(path.join(root,'Percolator/Incentives/Proofs/TargetOnce.lean'),'utf8').replace(/\r\n/g,'\n')
  const digest=s=>require('node:crypto').createHash('sha256').update(s).digest('hex')
  const start=source.indexOf('set_option autoImplicit false')
  const stop=source.indexOf("/-- One instruction, or a row of strangers' ones,")
  const defs=source.slice(start,stop)
  if(digest(source)!=='1ca17771f2ced398915420ef4d1035d795f3aef015c44cce05d32480b0cbfe40' ||
     digest(defs)!=='0fced1345b86fcd63a04c313a0e90db73cd25198524a66c09fe567fb338d733e')
    throw Error('Unexpected Incentives governance contract')
  fs.mkdirSync(path.join(contractRoot,'Percolator'),{recursive:true})
  fs.writeFileSync(path.join(contractRoot,'Percolator/DecisionContract.lean'),
    'import LeanSVM.Verify.PromiseWords\nimport Percolator.Incentives.Records\n\n'+defs+'end Percolator.Incentives\n')
  console.log('Pinned GovernanceKeeps definitions:',digest(defs))
}
function walk(name){
  if(mods.has(name))return
  const f=name.split('.').join('/')
  const generated=current && name==='Percolator.DecisionContract'
  const typed=current && (name==='Percolator.GovernanceModule' || name.startsWith('Percolator.Decision')
    || name.startsWith('DecisionGov.Genesis') || name.startsWith('DecisionGov.Distribution.'))
  const local=typed || (current && name.startsWith('DecisionGov.'))
  const cwd=generated?contractRoot:typed?path.join(base,'dispatch'):local?base:name.startsWith('LeanSVM')?svm:root
  const src=fs.readFileSync(path.join(cwd,f+'.lean'),'utf8')
  const deps=[...src.matchAll(/^(?:public\s+)?import\s+((?:LeanSVM|Percolator|DecisionGov)(?:\.[\w.]+)?)/gm)].map(x=>x[1])
  const out=path.join(cache,f+'.olean')
  mods.set(name,{name,cwd,f,out,deps,done:!local&&fs.existsSync(out)&&fs.statSync(out).size>0})
  deps.forEach(walk)
}
const insurance = process.argv.includes('--insurance')
const core = process.argv.includes('--core')
if ([insurance,core,dispatch,genesisLP].filter(Boolean).length>1) throw Error('Build one profile at a time')
if(dispatch) {
  contract()
  walk('LeanSVM.Compiler.Driver')
}
if(current) {
  walk('LeanSVM.Compiler.CertifyDriver')
  walk('LeanSVM.Compiler.DataLenBoundsCertify')
}
if(dispatch) {
  walk('Percolator.GovernanceModule')
  walk('Percolator.DecisionProofs')
  walk('Percolator.DecisionTrace')
  walk('Percolator.DecisionTheorems.All')
  walk('DecisionGov.GenesisVoteProofs')
  walk('DecisionGov.GenesisVoteDispatch')
  walk('DecisionGov.GenesisCreateProofs')
  walk('DecisionGov.GenesisBallotProofs')
  walk('DecisionGov.GenesisTerminalProofs')
  walk('DecisionGov.Distribution.Program')
  walk('DecisionGov.Distribution.Proofs.All')
}
const moduleName = core ? 'Core' : insurance ? 'Insurance' : 'Incentives'
const file = core ? 'percolator.so' : moduleName.toLowerCase()+'_module.so'
if (genesisLP) {
  walk('DecisionGov.GenesisLP')
  walk('DecisionGov.GenesisLPCore')
} else walk(core ? 'Percolator.Core.Program' : 'Percolator.' + moduleName + 'Module')
if (insurance) {
  walk('LeanSVM.Verify.DispatchRows')
  for (const name of ['Deposit','PotPayout','InitDex','CreateMarket']) walk('Percolator.Core.Impl.'+name)
}
const list=[...mods.values()]
let done=list.filter(x=>x.done).length
const run=(args,cwd)=>new Promise((resolve,reject)=>{
  const sub=spawn('lean',args,{cwd,stdio:'inherit',env:{...process.env,LEAN_PATH:cache,LEAN_NUM_THREADS:'1'}})
  sub.on('error',reject)
  sub.on('exit',code=>code===0?resolve():reject(Error('Lean failed: '+args.at(-1)+' ('+code+')')))
})
const free=()=>{const s=fs.statfsSync(base);return s.bsize*s.bavail}
const tick=()=>new Date().toISOString().slice(11,19)
async function build(){
  console.log(tick(),done,'of',list.length,'cached, free',free())
  const jobs=new Set()
  const max=Math.min(2,Math.max(1,Number(process.env.LEAN_JOBS||1)))
  while(done<list.length){
    const ready=list.filter(m=>!m.done&&!m.busy&&m.deps.every(d=>mods.get(d).done))
    for(const m of ready.slice(0,max-jobs.size)){
      // Avoid concurrent memory spikes and give the OS a chance to reclaim scratch space.
      for (let tries=0;free()<600000000 && tries<12;tries++)
        await new Promise(resolve=>setTimeout(resolve,5000))
      if(free()<600000000)throw Error('Low disk space, rerun to resume')
      fs.mkdirSync(path.dirname(m.out),{recursive:true})
      m.busy=true
      console.log(tick(),'starting',m.name)
      const flags=current && (m.name.startsWith('Percolator.Decision') || m.name.startsWith('DecisionGov.Genesis')
        || m.name.startsWith('DecisionGov.Distribution.') || m.name === 'DecisionGov.AccountKeys')
        ? ['-DwarningAsError=true'] : []
      const job=run([...flags,'-o',m.out,m.f+'.lean'],m.cwd).then(()=>{
        jobs.delete(job);m.done=true
        console.log(tick(),++done,'/',list.length,m.name,'free',free())
      })
      jobs.add(job)
    }
    if(!jobs.size)throw Error('Import cycle')
    await Promise.race(jobs)
  }
  if (process.argv.includes('--modules-only')) return
  const output=current?path.join(base,'build','dispatch-profile'):path.join(base,'build')
  if (genesisLP) {
    fs.mkdirSync(output,{recursive:true})
    await run(['-DwarningAsError=true','--run','scripts/certify.lean','genesis-lp','--certify'],base)
    return run(['-DwarningAsError=true','--run','scripts/certify.lean','genesis-lp-core','--certify'],base)
  }
  const manifest=JSON.parse(fs.readFileSync(path.join(root,'programs.json'),'utf8'))
  const entry=manifest.find(x=>x.file===file)
  if(current) {
    const gov=manifest.find(x=>x.file==='governance_module.so')
    if(gov.entry!=='Percolator.GovernanceModule.dispatch'||entry.entry!=='Percolator.Incentives.entry')
      throw Error('Upstream entry does not match dispatch profile')
    execFileSync(process.execPath,['scripts/check-layout.mjs',root,'--dispatch'],{cwd:base,stdio:'inherit'})
    fs.mkdirSync(output,{recursive:true})
    await run(['-DwarningAsError=true','--run','scripts/certify.lean','governance','--certify'],base)
    const produced=fs.readFileSync(path.join(output,gov.file))
    const digest=require('node:crypto').createHash('sha256').update(produced).digest('hex')
    if(digest!=='da30ca8c5ac71c42b56bdca45c2a80e6b3bbb7bd4596f24271e0bd7788361d21')
      throw Error('Unexpected decision producer: '+digest)
    await run(['-DwarningAsError=true','--run','scripts/emit.lean','genesis-vote'],base)
    const genesis=fs.readFileSync(path.join(base,'build','GenesisVote.so'))
    const genesisDigest=require('node:crypto').createHash('sha256').update(genesis).digest('hex')
    if(genesisDigest!=='e4757a311e18933d1a95e7662c5874cd5c45c8c76bd057394010f7f0a3040de0')
      throw Error('Unexpected Genesis Vote program: '+genesisDigest)
    await run(['-DwarningAsError=true','--run','scripts/emit.lean','distribution'],base)
    const dist=fs.readFileSync(path.join(base,'build','Distribution.so'))
    const distDigest=require('node:crypto').createHash('sha256').update(dist).digest('hex')
    if(distDigest!=='f9a688b53271e48ab48d8d60626b644b48d3411b4047bbc445435b8eab34e189')
      throw Error('Unexpected Distribution program: '+distDigest)
  }
  if(current) await run(['-DwarningAsError=true','--run','scripts/certify.lean','incentives','--certify'],base)
  else await run(['--run','scripts/emit-incentives.lean',moduleName],base)
  const elf=fs.readFileSync(path.join(output,entry.file))
  const hash=require('node:crypto').createHash('sha256').update(elf).digest('hex')
  if(hash!==entry.sha256||elf.length!==entry.size)throw Error('ELF differs from programs.json: '+hash)
  console.log('Matched pinned '+moduleName+' program:',hash)
  if (insurance) {
    fs.mkdirSync(path.join(cache,'scripts'),{recursive:true})
    await run(['-DwarningAsError=true','-o',path.join(cache,'scripts','CoreInsurance.olean'),'scripts/CoreInsurance.lean'],base)
    await run(['--run','scripts/emit-insurance-core.lean'],base)
  }
}
build().catch(e=>{console.error(e);process.exitCode=1})
