# Reproducing the checks

Use the repository root as the working directory. The intended environment is 64-bit Lean 4.33.0 and Node.js 24. The toolchain file pins Lean. The Lake manifest pins Mathlib at `db584cd6d46c92f209a44c0f1c829460d327499d` and records its dependencies. Use the versions in these files. Preserve source bytes, including line endings.

## Fresh checkout

Install Elan and Node.js before starting. The commands below fetch dependencies and cached Mathlib objects. Project modules are built from source. Keep the build directory absent for a clean test.

```sh
lean --version
node --version
node scan.cjs
node verify.cjs
lake exe cache get
lake env node build.cjs
lake env node check.cjs
```

Lake supplies the dependency environment. The Node builder handles the project's multiple source roots after flattening them under src. Running Lake alone does not compile the module list. The builder uses one process by default. Set JOBS to 2 only if the machine can load two independent Mathlib environments without memory or file-read failures.

For an offline build, use the pinned Lean binary and set LEAN_PATH to the compiled Mathlib library directory and the library directories of its dependencies. Omit all previous project output directories from LEAN_PATH. Run the two Node commands above without the `lake env` prefix. To use a different empty output directory, run `node build.cjs src fresh modules.txt` followed by `node check.cjs fresh`.

## Interrupted runs

For a trusted local build with unchanged sources, dependencies, compiler, and search paths, use `lake env node build.cjs src build modules.txt --resume`. The builder checks the source and path fingerprint. Resume is not a clean test. Do not use outputs from an untrusted build or combine artifacts from different revisions. After a compilation error, inspect the log next to the affected object.

## Evidence

1. The source scan checks module digests and flags proof placeholders, axiom declarations and selected unsafe constructs. A lexical scan alone cannot establish soundness.
2. Audit.lean imports the joint environment, checks ownership of every indexed declaration, rejects local axioms, checks all theorem dependencies against a three-axiom allowlist and prints declaration types.
3. Replay.lean reads project objects into a separate declaration table. It imports external dependencies into an empty project environment before calling Lean's kernel replay. Compiler-generated unsafe recursors are counted separately. Copies of a theorem with identical name, type, universe parameters and mutual group are counted once.
4. The checker also checks Trace.lean, compares its proof-body traversal to ProofPaths.tsv for every row, and emits audit.log, trace.log, replay.log, coverage.tsv and types.json. The archived types are compressed. Use `node -e "require('fs').writeFileSync('types.json', require('zlib').gunzipSync(require('fs').readFileSync('types.json.gz')))"` to inspect them without compiling.

The GitHub workflow performs source checks on pushes and pull requests. The full verification job requires a manually triggered workflow on a trusted self-hosted Linux runner labelled lean433, with Node.js 24 and Elan installed. Run it only on reviewed revisions. The workflow has not been executed on GitHub.
