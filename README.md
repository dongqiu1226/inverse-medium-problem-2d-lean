# Increasing stability for inverse medium scattering with multi-frequency data in two dimensions

**Dong Qiu, Xiang Xu, Ruiting Zhao, and Yue Zhao**

[Read the paper (PDF)](manuscript.pdf) · [Lean source and proof guide (ZIP)](LeanSource.zip) · [Manuscript index](Results34.tsv) · [Kernel audit](Audit.txt)

## Manuscript and proofs

The principal arguments underlying Theorems 1.1&ndash;1.3 and Corollary 1.1 have been formalized in the Lean 4 proof assistant using Mathlib, subject to explicitly documented analytical hypotheses. The formalization comprises 3,708 Lean modules, with a detailed correspondence covering 34 results of the paper. The proofs have undergone extensive kernel verification, including the replay of more than 54,000 distinct declarations. The source code, together with notes on the formal statements, proofs, and their dependencies, is available at [dongqiu1226/inverse-medium-problem-2d-lean](https://github.com/dongqiu1226/inverse-medium-problem-2d-lean).

The combined proof assumes, among other inputs, compact-time Egorov and operator composition estimates. The index includes intermediate results and conditional implications. The baseline replay covered 54,644 distinct declarations, with subsequent extensions checked incrementally. A full independent rebuild of this snapshot remains pending.

| Paper | Where to start in the extracted archive |
| --- | --- |
| Theorem 1.1 | `src/Standalone21.lean` |
| Combined stability and instability estimates | `src/FullRates21.lean` and `Parameters21.md` |
| Dense observations | `src/LocalRates21.lean` |
| All 34 entries | `README.md` and `Mapping.md` |

## Build and check

Extract LeanSource.zip. From the directory containing lean-toolchain, use Lean 4.33.0 and Node.js 24. See BUILD.md for prerequisites.

```sh
node scan.cjs
node verify.cjs
lake exe cache get
lake env node build.cjs
lake env node check.cjs
```

Source archive SHA-256 is `abb12fd9c45b316b3d95d77ed59d786ba51f9d96cee26be8621ca4c591e7174c`.

## License and citation

The [MIT License](LICENSE) covers the original project software and its technical documentation. The manuscript is excluded. Copyright in the paper remains with its authors. Please cite the paper above and the repository commit used for your work.

