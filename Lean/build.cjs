// Run in a clean Lean environment containing only external dependencies.
const fs=require('node:fs'), p=require('node:path'), cp=require('node:child_process')
const crypto=require('node:crypto'), os=require('node:os')
const read=f=>fs.readFileSync(f,'utf8').replace(/^\uFEFF/,'')
const hash=f=>crypto.createHash('sha256').update(fs.readFileSync(f)).digest('hex')
const root=p.resolve(process.argv[2]||'src'), out=p.resolve(process.argv[3]||'build')
const jobs=Number(process.env.JOBS||1), resume=process.argv.includes('--resume')
const mods=read(process.argv[4]||'modules.txt').trim().split(/\s+/)
const local=new Set(mods), done=new Set(), active=new Set(), pending=new Map()
const source=m=>p.join(root,m.replaceAll('.','/')+'.lean')
const base=m=>p.join(out,m.replaceAll('.','/'))
const version=cp.execFileSync('lean',['--version'],{encoding:'utf8'}).trim()
if(!version.includes('version 4.33.0,'))throw Error('Expected Lean 4.33.0')
if(!Number.isSafeInteger(jobs)||jobs<1||local.size!==mods.length)throw Error('Invalid worker count or duplicate module')
const external=process.env.LEAN_PATH||''
for(const dir of external.split(p.delimiter).filter(Boolean)){
 for(const marker of ['MainTheorems.olean','Helmholtz/Data.olean','UnifiedPaper.olean'])
  if(fs.existsSync(p.join(dir,marker)))throw Error('Project objects on dependency path: '+dir)
}
if(!resume)fs.mkdirSync(out,{recursive:false})
const id=crypto.createHash('sha256').update(version).update(external).update(root).update(hash('lake-manifest.json'))
const inputs=new Map()
for(const m of mods){
 if(!/^\w+(?:\.\w+)*$/.test(m))throw Error('Unexpected module name')
 const code=read(source(m)),sha=hash(source(m))
 const deps=[...code.matchAll(/^(?:public |private |meta )*import[ \t]+([\w.]+)/gm)].map(x=>x[1]).filter(d=>local.has(d))
 inputs.set(m,sha)
 id.update(m).update(sha)
 pending.set(m,deps)
}
const stamp=id.digest('hex'), key=p.join(out,'build.id')
if(resume&&read(key)!==stamp)throw Error('Changed source, toolchain or environment')
fs.writeFileSync(key,stamp)
if(resume)for(const [m,deps] of pending){
 const b=base(m)
 if(fs.existsSync(b+'.ok')){
  if(read(b+'.ok')!==stamp+' '+hash(b+'.olean'))throw Error('Changed object: '+m)
  done.add(m);pending.delete(m)
 }
}
process.env.LEAN_PATH=[out,external].filter(Boolean).join(p.delimiter)
const delay=ms=>new Promise(resolve=>setTimeout(resolve,ms))
let failed=false
async function compile(m){
 const b=base(m)
 fs.mkdirSync(p.dirname(b),{recursive:true})
 for(let attempt=0;attempt<4;attempt++){
  if(attempt)await delay(15000*attempt)
  if(failed)return
  if(inputs.get(m)!==hash(source(m)))throw Error('Source changed: '+m)
  const log=b+'.'+Date.now()+'.log',fd=fs.openSync(log,'wx')
  const child=cp.spawn('lean',['-j1','-R',root,'-o',b+'.olean',source(m)],{stdio:['ignore',fd,fd],windowsHide:true})
  fs.closeSync(fd)
  const status=await new Promise((resolve,reject)=>{child.on('error',reject);child.on('close',resolve)})
  const t=read(log)
  if(status===0&&fs.existsSync(b+'.olean')&&!/uses .sorry.|sorryAx|error:/.test(t)){
   if(inputs.get(m)!==hash(source(m)))throw Error('Source changed during build: '+m)
   fs.writeFileSync(b+'.ok',stamp+' '+hash(b+'.olean'))
   done.add(m)
   console.log(new Date().toISOString(),done.size,mods.length,m)
   return
  }
  if(attempt===3||!/failed to read file|out of memory/i.test(t))throw Error(m+' '+log+'\n'+t.slice(-1400))
  console.warn('Transient read error',m,attempt+1,log)
 }
}
function tick(){
 if(failed)return
 for(const [m,deps] of pending){
  if(active.size>=jobs||active.size&&os.freemem()<7e9)return
  if(!deps.every(x=>done.has(x)))continue
  pending.delete(m);active.add(m)
  compile(m).catch(e=>{failed=true;process.exitCode=1;console.error(e)}).finally(()=>{active.delete(m);tick()})
 }
 if(!active.size&&pending.size)throw Error('Unresolved dependency cycle')
 if(!active.size)console.log('Completed',done.size,'modules')
}
tick()
