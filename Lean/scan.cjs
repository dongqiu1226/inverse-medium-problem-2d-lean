const fs=require('node:fs'),crypto=require('node:crypto')
const modules=fs.readFileSync('modules.txt','utf8').trim().split(/\s+/)
const manifest=[],issues=[]
for(const m of modules){
 const f='src/'+m.replaceAll('.','/')+'.lean',buf=fs.readFileSync(f)
 manifest.push(crypto.createHash('sha256').update(buf).digest('hex')+'  '+f)
 let depth=0,quoted=false
 for(const [i,line] of buf.toString('utf8').split('\n').entries()){
  let code=''
  for(let j=0;j<line.length;j++){
   let c=line[j],pair=line.slice(j,j+2)
   if(quoted){if(c==='\\')j++;else if(c==='"')quoted=false;continue}
   if(!depth&&pair==='--')break
   if(pair==='/-'){depth++;j++;code+=' ';continue}
   if(depth){if(pair==='-/'){depth--;j++}continue}
   if(c==='"'){quoted=true;continue}
   code+=c
  }
  if(/\b(sorry|admit|sorryAx|axiom|axioms|native_decide|implemented_by|extern|unsafe|(?<!\.)partial)\b/.test(code.replace(/#print\s+axioms/g,'')))issues.push([f,i+1,code.trim()].join('\t'))
 }
 if(depth||quoted)issues.push(f+'\tEOF\tcheck lexer state')
}
const sha=manifest.join('\n')+'\n'
if(fs.existsSync('SHA256SUMS')&&fs.readFileSync('SHA256SUMS','utf8')!==sha)throw Error('Source digest mismatch')
fs.writeFileSync('SHA256SUMS',sha)
fs.writeFileSync('scan.tsv',['path\tline\tsource',...issues].join('\n')+'\n')
console.log(modules.length,'modules',issues.length,'flags')
if(issues.length){console.log(issues.slice(0,6));process.exitCode=1}
