// Node.js 24. Run from the repository root. No network for the default checks.
const fs = require('node:fs')
const path = require('node:path')
const cp = require('node:child_process')
const crypto = require('node:crypto')
const assert = require('node:assert/strict')
const root = __dirname
const archive = path.join(root, 'LeanSource.zip')
const hash = file => crypto.createHash('sha256').update(fs.readFileSync(file)).digest('hex')
assert.equal(hash(archive), 'abb12fd9c45b316b3d95d77ed59d786ba51f9d96cee26be8621ca4c591e7174c', 'Unexpected source archive')
const mode = process.argv[2] || 'source'
assert(['source', 'full', 'resume'].includes(mode), 'Expected source, full or resume')
const dir = fs.mkdtempSync(path.join(root, '.check-'))
const run = (bin, args, cwd = dir) => cp.execFileSync(bin, args, {cwd, stdio:'inherit'})
const extract = dest => process.platform === 'win32'
  ? run('tar', ['-xf', archive, '-C', dest])
  : run('unzip', ['-q', archive, '-d', dest])
try {
  extract(dir)
  run(process.execPath, ['scan.cjs'])
  run(process.execPath, ['verify.cjs'])
  for (const name of ['Results34.tsv','Axioms.tsv']) {
    const copy = path.join(root, name)
    if (fs.existsSync(copy)) assert.equal(fs.readFileSync(copy,'utf8').replace(/\r/g, '').trimEnd(), fs.readFileSync(path.join(dir,name),'utf8').replace(/\r/g, '').trimEnd(), name)
  }
  const tree = path.join(root, 'Lean')
  if (fs.existsSync(tree)) {
    for (const name of fs.readdirSync(dir, {recursive:true})) {
      const item = path.join(dir,name)
      if (fs.statSync(item).isFile()) assert.equal(hash(item), hash(path.join(tree,name)), name)
    }
    console.log('Expanded Lean tree matches archived files.')
  }
  console.log('Source and metadata checks passed. No Lean compilation in this step.')
  if (mode !== 'source') {
    const out = path.join(root, '.lean-rebuild')
    if (mode === 'full') {
      fs.mkdirSync(out)
      extract(out)
    } else {
      for (const name of fs.readdirSync(dir,{recursive:true})) {
        const item = path.join(dir,name)
        if (fs.statSync(item).isFile() && name !== 'coverage.tsv') assert.equal(hash(item),hash(path.join(out,name)),name)
      }
    }
    console.log('Build and logs in', out)
    run('lake', ['exe','cache','get'], out)
    const args = ['env','node','build.cjs','src','build','modules.txt']
    if (mode === 'resume' && fs.existsSync(path.join(out,'build','build.id'))) args.push('--resume')
    run('lake', args, out)
    run('lake', ['env','node','check.cjs'], out)
    console.log('Lean build, audit, trace and kernel replay completed.')
  }
} finally {
  fs.rmSync(dir, {recursive:true, force:true})
}
