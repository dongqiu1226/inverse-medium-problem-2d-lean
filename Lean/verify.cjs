// Validate the public tree and compare the archived evidence to the paper index.
const fs = require('node:fs')
const path = require('node:path')
const crypto = require('node:crypto')
const zlib = require('node:zlib')
const assert = require('node:assert/strict')
const utf8 = new TextDecoder('utf8', {fatal:true})
const read = f => utf8.decode(fs.readFileSync(f))
const digest = f => crypto.createHash('sha256').update(fs.readFileSync(f)).digest('hex')
const table = f => read(f).trimEnd().split(/\r?\n/).slice(1).map(x=>x.split('\t'))
const modules = read('modules.txt').trim().split(/\s+/)
const sources = new Set(modules.map(m=>'src/'+m.replaceAll('.','/')+'.lean'))
assert.equal(sources.size, modules.length)
const entries = table('Results34.tsv')
assert.equal(entries.length,34)
assert.equal(new Set(entries.map(x=>x[1])).size,34)
const names = new Set(entries.flatMap(x=>x[4].trim().split(/\s+/)))
assert.equal(names.size,159)
const types = JSON.parse(utf8.decode(zlib.gunzipSync(fs.readFileSync('types.json.gz'))))
const summary = table('Axioms.tsv')
const audit = read('Audit.lean')
assert.equal(summary.length,Object.keys(types).length)
assert.equal(new Set(summary.map(x=>x[0])).size,summary.length)
for(const n of names)assert(types[n],n)
for(const [name,mod,axioms,length] of summary){
 const item=types[name]
 assert(item && item.module===mod && modules.includes(mod) && item.type.length===Number(length),name)
 assert.equal(item.axioms,axioms)
 assert(audit.includes(name),name)
 for(const a of axioms.slice(1,-1).split(',').map(x=>x.trim()).filter(Boolean))
   assert(['propext','Classical.choice','Quot.sound'].includes(a),name+' '+a)
 assert(!/sorryAx|⋯/.test(item.type),name)
}
for(const [mod,hash] of table('Integration.tsv')){
 assert.equal(digest('src/'+mod+'.lean'),hash)
 assert(modules.includes(mod))
}
assert.equal(table('Integration.tsv').length,modules.length-3544)
const coverage=table('coverage.tsv')
assert.equal(coverage.length,34)
for(const [i,row] of entries.entries()){
 assert.equal(row[0],String(i+1))
 assert.deepEqual(coverage[i].slice(0,4),row.slice(0,4))
 assert.equal(coverage[i][5],row[4])
 assert.equal(+coverage[i][4],row[4].trim().split(/\s+/).length)
}
const locked=JSON.parse(read('lake-manifest.json')).packages
assert(locked.every(x=>x.type==='git'&&/^[0-9a-f]{40}$/.test(x.rev)))
assert(read('lakefile.toml').includes(locked.find(x=>x.name==='mathlib').rev))
assert.equal(read('lean-toolchain').trim(),'leanprover/lean4:v4.33.0')
const allowed=new Set(['LocalParameters.md','SymbolParameters.md','FixedSymbolAudit.md','ObservedParameters.md','CurrentScope.md','SectionAuditAddendum.md','FullRatesEdges.tsv','FullRatesPaths.tsv','FullRatesInputs.tsv','Parameters21.md','Section24Paths.tsv','Section24Audit.md','CompactEdges.tsv','CompactRoutes.tsv','SectionPaths.tsv','ProofEdges.tsv','BodyRoutes.tsv','RatesPaths.tsv','IndexReview.md','B9.md','Trace.lean','Surface.md','ProofPaths.tsv','.gitattributes','.gitignore','.github/workflows/lean.yml','Audit.lean','Replay.lean','Axioms.tsv','Integration.tsv','Results34.tsv','coverage.tsv','modules.txt','SHA256SUMS','types.json.gz','lake-manifest.json','lakefile.toml','lean-toolchain','build.cjs','scan.cjs','check.cjs','verify.cjs','scan.tsv','README.md','AUDIT.md','External.md','BUILD.md','Mapping.md','Open.md','MathematicalReview.md','LICENSE'])
for(const file of fs.readdirSync('.',{recursive:true}).map(x=>x.replaceAll('\\','/'))){
 if(file.startsWith('.git/')||file==='.git')continue
 const st=fs.lstatSync(file)
 assert(!st.isSymbolicLink(),file)
 if(st.isDirectory())continue
 assert(allowed.has(file)||sources.has(file),file)
 assert(st.size<100000000,file)
 if(file.endsWith('.gz'))continue
 const t=read(file)
 assert(!/[\u0000\uFFFD]|\p{Script=Han}/u.test(t),file)
 assert(!/(?:[a-z]:[\\/]Users[\\/]|\/(?:home|Users|mnt|private|tmp)\/[a-z0-9_-]+\/)|[\w+-]+@[\w-]+\.[a-z]{2,}/i.test(t),file)
 if(file.endsWith('.md'))for(const [,dest] of t.matchAll(/\]\(([^)]+)\)/g)){
  if(/^(?:https?:|#)/.test(dest))continue
  const [f,ref]=dest.split('#')
  assert(fs.existsSync(f),file+' '+f)
  if(ref && /^L\d+$/.test(ref))assert(read(f).split('\n').length>=Number(ref.slice(1)),dest)
 }
}
console.log('Validated',modules.length,'modules,',names.size,'indexed declarations,',summary.length,'archived types and',entries.length,'results.')

const paths=table('ProofPaths.tsv')
assert.equal(paths.length,34)
for(const [i,[id,tag,result,num,...hits]] of paths.entries()){
 const row=entries[i],ds=row[4].split(/\s+/),locations=row[5].split(/\s+/)
 assert.deepEqual([id,tag,result],row.slice(0,3))
 assert.equal(Number(num),ds.length)
 assert.equal(locations.length,ds.length)
 assert.equal(hits.length,read('ProofPaths.tsv').split('\n')[0].split('\t').length-4)
 for(const h of hits)if(h!=='-')for(const d of h.split(/\s+/))assert(ds.includes(d),d)
 for(const [j,name] of ds.entries()){
  const [file,line]=locations[j].split(':')
  assert.equal(file,'src/'+types[name].module.replaceAll('.','/')+'.lean')
  assert(read(file).split(/\r?\n/)[Number(line)-1].includes(name.split('.').at(-1)),name)
 }
}
const checksums=read('SHA256SUMS').trim().split(/\r?\n/)
assert.equal(checksums.length,modules.length)
for(const [i,c] of checksums.entries()){
 const file='src/'+modules[i].replaceAll('.','/')+'.lean'
 assert.equal(c,digest(file)+'  '+file)
}
console.log('Checked source lines, proof index and all source hashes.')

const alternatives=table('ProofEdges.tsv'),sections=table('SectionPaths.tsv'),found=table('BodyRoutes.tsv')
const links=new Set(),witnesses=new Map()
function addPath(root,target,n,s){
 const chain=s.split(' -> ')
 assert.equal(chain.length,+n+1);assert.equal(chain[0],root);assert.equal(chain.at(-1),target)
 for(let j=1;j<chain.length;j++)links.add(chain[j-1]+' '+chain[j])
}
for(const [i,r,t,n,s] of alternatives){assert(entries[+i-1]);addPath(r,t,n,s)}
assert.equal(alternatives.length,8)
assert.equal(new Set(alternatives.map(row=>row[0])).size,7)
assert.equal(links.size,40)
for(const [k,r,m,t,n,s] of sections){assert(modules.includes(m));addPath(r,t,n,s)}
assert.equal(sections.length,106)
assert.equal(links.size,121)
for(const [r,t,n,s] of found){
 addPath(r,t,n,s)
 if(!witnesses.has(r))witnesses.set(r,new Set())
 assert(!witnesses.get(r).has(t))
 witnesses.get(r).add(t)
}
const headers=read('ProofPaths.tsv').split(/\r?\n/)[0].split('\t')
for(const [r,targets] of witnesses){
 const j=headers.indexOf(r.split('.').at(-1))
 assert(j>=4)
 for(const [i,row] of entries.entries())assert.equal(row[4].split(' ').filter(d=>targets.has(d)).join(' ')||'-',paths[i][j],r+' '+row[1])
}
const check=read('Trace.lean')
assert(check.includes('let edgePairs := ("'+[...links].join(' ')+'"'))
assert(check.includes('v.getUsedConstantsAsSet.contains y'))
console.log('Verified',links.size,'direct edge specifications for',witnesses.size,'entry points, including the 40 historical edges.')

const compactEdges=table('CompactEdges.tsv')
assert.equal(compactEdges.length,14)
assert.equal(new Set(compactEdges.map(row=>row.join(' '))).size,14)
assert(check.includes('let edgePairs := ("'+compactEdges.map(row=>row.join(' ')).join(' ')+'"'))
const compactPaths=table('CompactRoutes.tsv')
const rootsByLabel=new Map()
for(const [r,d,mod,k,s] of compactPaths){
 const chain=s.split(' -> ')
 assert.equal(chain.length,+k+1)
 assert.equal(chain[0],r)
 assert.equal(chain.at(-1),d)
 assert(modules.includes(mod))
 if(!rootsByLabel.has(r))rootsByLabel.set(r,new Set())
 rootsByLabel.get(r).add(d)
}
const label='Helmholtz.Instability.P1HS.Cone.compact_results_21'
assert(rootsByLabel.has(label))
assert.equal([...rootsByLabel.get(label)].filter(n=>names.has(n)).length,83)
for(const [r,ds] of rootsByLabel){
 const j=headers.includes(r)?headers.indexOf(r):headers.indexOf(r.split('.').at(-1))
 assert(j>=4)
 for(const [i,row] of entries.entries())assert.equal(row[4].split(' ').filter(d=>ds.has(d)).join(' ')||'-',paths[i][j],r+' '+row[1])
}
console.log('Verified compact path index and 14 additional direct reference specifications.')

const records24=table('Section24Paths.tsv'),scopes24=new Set(),edges24=new Set()
const confirmed=new Set([...links,...compactEdges.map(e=>e.join(' '))])
assert.equal(confirmed.size,279)
for(const [r,m,t,k,path] of records24){
 const ns=path.split('|')
 assert.equal(ns[0].split('.').at(-1),r)
 assert.equal(ns.at(-1),t)
 assert(modules.includes(m))
 assert.equal(ns.length,+k+1)
 scopes24.add(r)
 for(let j=1;j<ns.length;j++){
   const edge=ns[j-1]+' '+ns[j]
   if(!confirmed.has(edge))edges24.add(edge)
 }
}
assert.equal(records24.length,574)
assert.equal(scopes24.size,7)
assert.equal(edges24.size,237)
assert(check.includes('let edgePairs := ("'+[...edges24].join(' ')+'"'))
console.log('Verified 574 Section 2-4 path specifications from seven roots, including 237 additional direct edges.')

const rateEdges=table('FullRatesEdges.tsv')
assert.equal(rateEdges.length,26)
assert.equal(new Set(rateEdges.map(row=>row.join(' '))).size,26)
assert(check.includes('let edgePairs := ("'+rateEdges.map(row=>row.join(' ')).join(' ')+'"'))
const rateTargets=new Map()
for(const [r,d,m,k,path] of table('FullRatesPaths.tsv')){
 const ns=path.split(' -> ')
 assert.equal(ns[0],r);assert.equal(ns.at(-1),d);assert.equal(ns.length,+k+1)
 assert(modules.includes(m))
 if(!rateTargets.has(r))rateTargets.set(r,new Set())
 rateTargets.get(r).add(d)
}
for(const [r,targets] of rateTargets){
 const j=headers.includes(r)?headers.indexOf(r):headers.indexOf(r.split('.').at(-1))
 assert(j>=4)
 for(const [i,row] of entries.entries())assert.equal(row[4].split(' ').filter(d=>targets.has(d)).join(' ')||'-',paths[i][j],r+' '+row[1])
}
const full='Helmholtz.Instability.P1HS.Cone.full_rates_21'
const dc='Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass.'
for(const name of ['unmask_unit','residual_cut','smooth_dependence'])assert(rateTargets.get(full).has(dc+name))
assert(!rateTargets.get(full).has(dc+'cutoff_from_composition'))
const handoff=table('FullRatesInputs.tsv')
assert.equal(handoff.length,7)
for(const [m,s,o] of handoff){
 assert.equal(digest('src/'+m+'.lean'),s.toLowerCase())
 const rec=table('Integration.tsv').find(r=>r[0]===m)
 assert.equal(rec[2],o.toLowerCase())
}
const mark=String.fromCharCode(96).repeat(3)
const excerpt=read('Parameters21.md').split(mark+'lean\n')[1].split(mark)[0].trimEnd()
assert(read('src/FullRates21.lean').includes(excerpt+' := by'))
console.log('Checked the rate declaration, input digests and 26 new direct reference specifications.')
