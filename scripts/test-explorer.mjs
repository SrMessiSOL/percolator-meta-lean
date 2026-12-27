import fs from 'node:fs'
import vm from 'node:vm'
import assert from 'node:assert/strict'

const html=fs.readFileSync(new URL('../build/Genesis-Lab.html',import.meta.url),'utf8')
const controls={}
for (const [,id] of html.matchAll(/ id="(\w+)"/g)) controls[id]={style:{}}
Object.assign(controls.coin,{value:100000})
controls.settled.value=3000
controls.gift.value=0
controls.floor.value=2
controls.auth.checked=controls.stake.checked=true
const buttons=Array.from(html.matchAll(/data-amounts="(\d+,\d+)"/g),([,amounts])=>({
  dataset:{amounts},classList:{toggle(){}},setAttribute(){}
}))
const document={
  getElementById:id=>controls[id],querySelectorAll:()=>buttons,
  addEventListener:(type,fn)=>{document[type]=fn}
}
vm.runInNewContext(html.split('<script>')[1].split('</script>')[0],{document},{timeout:2000})
const status=()=>controls.title.textContent
assert.equal(controls.lack.textContent,'7.000 USDC')
for (const [i,exp] of ['Falta una parte','Alcanza solo','Alcanzaría','Alcanzaría'].entries()){
  buttons[i].onclick()
  assert.ok(status().startsWith(exp))
}
let samples=0
for(let f=0;f<3;f++) for(let i=0;i<=20;i++) for(let j=0;j<=20;j++) for(let k=0;k<=20;k++){
  controls.floor.value=f
  controls.coin.value=i*5000
  controls.settled.value=j*500
  controls.gift.value=k*500
  document.input()
  const units=Math.min(i,j+k)
  const expected=units==0?'Falta una parte':units<[4,12,20][f]?'Alcanza solo':'Alcanzaría'
  assert.ok(status().startsWith(expected))
  samples++
}
controls.stake.checked=false
document.input()
assert.equal(status(),'Falta el stake')
controls.auth.checked=false
document.input()
assert.equal(status(),'Falta autorización')
buttons[2].onclick()
assert.ok(status().startsWith('Alcanzaría'))
console.log('PASS  '+samples+' UI combinations, 4 presets, missing stake, missing authority and reset (DOM stub)')
