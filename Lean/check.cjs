const fs=require('node:fs'), path=require('node:path'), cp=require('node:child_process')
const read=f=>fs.readFileSync(f,'utf8').replace(/^\uFEFF/,'')
const rows=read('Results34.tsv').trimEnd().split(/\r?\n/).slice(1).map(x=>x.split('\t'))
const names=new Set(rows.flatMap(x=>x[4].trim().split(/\s+/)))
const modules=read('modules.txt').trim().split(/\s+/)
if(rows.length!==34||names.size!==159||new Set(modules).size!==modules.length||modules.length<3544)throw Error('Scope mismatch')
const dir=path.resolve(process.argv[2]||'build')
process.env.LEAN_PATH=[dir,process.env.LEAN_PATH].filter(Boolean).join(path.delimiter)
function run(log,args,expected){
 const fd=fs.openSync(log,'w')
 const x=cp.spawnSync('lean',args,{stdio:['ignore',fd,fd]})
 fs.closeSync(fd)
 const result=read(log)
 if(x.status!==0||!expected.test(result))throw Error(log+' '+result.slice(-600))
 console.log(result.trimEnd().split('\n').pop())
}
if(!process.argv[3]){
 run('audit.log',['-j1','Audit.lean'],new RegExp('AuditComplete '+modules.length+' modules'))
 run('trace.log',['-j1','Trace.lean'],/TraceComplete \d+ theorems/)
 const proofs=read('ProofPaths.tsv').trim().split(/\r?\n/).map(x=>x.split('\t'))
 const roots=proofs.shift().slice(4)
 const pathResults=new Map(roots.map(n=>[n,new Map()]))
 for(const [,r,d,v] of read('trace.log').matchAll(/^Reached (\S+) (\S+) (true|false)/gm)){
   const tag=pathResults.has(r)?r:r.split('.').at(-1)
   if(!pathResults.has(tag))throw Error('Unknown proof entry '+r)
   pathResults.get(tag).set(d,v==='true')
 }
 for(const [i,[id,tag,result,number,...expected]] of proofs.entries()){
  const names=rows[i][4].split(/\s+/)
  if(rows[i][0]!==id||rows[i][1]!==tag||rows[i][2]!==result||+number!==names.length||expected.length!==roots.length)throw Error('Invalid proof row '+id)
  for(const [j,r] of roots.entries()){
   const verified=names.filter(n=>{
    if(!pathResults.get(r).has(n))throw Error('Missing trace '+r+' '+n)
    return pathResults.get(r).get(n)
   }).join(' ')||'-'
   if(verified!==expected[j])throw Error('Trace mismatch '+r+' '+tag)
  }
 }
 console.log('Proof paths reproduced for '+roots.length+' entries and '+proofs.length+' manuscript results.')
 run('replay.log',['-j1','--run','Replay.lean'],/Kernel replay complete for \d+ declarations/)
}
const audit=read(process.argv[3]||'audit.log')
const types=new Map()
for(const m of audit.matchAll(/^ActualType (\S+) ([\s\S]*?)^CheckedDecl (\S+) (\S+) (\[[^\]]*\])/gm)){
 if(m[1]!==m[3]||!modules.includes(m[4])||/⋯|sorryAx/.test(m[2]))throw Error(m[1])
 types.set(m[1],{module:m[4],axioms:m[5].replace(/\s+/g," "),type:m[2].trim()})
}
for(const n of names)if(!types.has(n))throw Error('Missing '+n)
fs.writeFileSync('types.json',JSON.stringify(Object.fromEntries(types),null,2))
fs.writeFileSync('coverage.tsv',['id\ttag\tresult\ttex_lines\tindexed\tdeclarations',...rows.map(x=>[...x.slice(0,4),x[4].trim().split(/\s+/).length,x[4]].join('\t'))].join('\n')+'\n')
console.log(rows.length,'groups',names.size,'indexed',types.size,'total')
