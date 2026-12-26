const fs=require('fs'),vm=require('vm'),assert=require('assert')
const dom={},c={document:{getElementById:id=>dom[id]??={}}}
vm.runInNewContext(fs.readFileSync('index.html','utf8').split('<script>')[1].split('</script>')[0],c)
for(let i=0;i<729;i++){
 const s=i.toString(3).padStart(6,'0').replaceAll('2','?')
 c.preset(s)
 const r=c.classify(s)
 const works=[s.slice(0,3),s.slice(3)].every(x=>x.includes('1'))
 const blocked=[0,1,2].every(j=>s[j]=='0'||s[j+3]=='0')
 assert.equal(r.yes==r.total,works&&blocked)
 assert.equal(r.total,2**[...s].filter(x=>x=='?').length)
}
for(let m=0;m<8;m++){
 const signals=[0,1,2,3].map(x=>[x&1,x>>1,(x&1)^(x>>1)])
 const seen=signals.map(v=>v.filter((_,i)=>m&(1<<i)).join(''))
 assert.equal(c.ok(m),signals.every((x,i)=>x[2]==signals[seen.indexOf(seen[i])][2]))
}
console.log('UI logic PASS: 729 logs, 8 masks')
const eng={document:c.document}
vm.runInNewContext(fs.readFileSync('en.html','utf8').split('<script>')[1].split('</script>')[0],eng)
for(let i=0;i<729;i++){
 const s=i.toString(3).padStart(6,'0').replaceAll('2','?')
 eng.preset(s)
 assert.deepEqual(eng.classify(s),c.classify(s))
}
console.log('English reader parity PASS: 729 logs')
