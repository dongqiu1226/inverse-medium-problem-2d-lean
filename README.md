# Increasing stability for inverse medium scattering with multi-frequency data in two dimensions

**Dong Qiu, Xiang Xu, Ruiting Zhao, and Yue Zhao**

[Read the paper (PDF)](manuscript.pdf) · [Lean source and proof guide (ZIP)](LeanSource.zip) · [Main proofs](MainProofs.md) · [34 results](TheoremMap.md) · [Verification guide](Verification.md)

## Manuscript and proofs

The principal arguments underlying Theorems 1.1&ndash;1.3 and Corollary 1.1 have been formalized in the Lean 4 proof assistant using Mathlib, subject to explicitly documented analytical hypotheses. The formalization comprises 3,708 Lean modules, with a detailed correspondence covering 34 results of the paper. The proofs have undergone extensive kernel verification, including the replay of more than 54,000 distinct declarations. The source code, together with notes on the formal statements, proofs, and their dependencies, is available at [dongqiu1226/inverse-medium-problem-2d-lean](https://github.com/dongqiu1226/inverse-medium-problem-2d-lean).

The combined proof uses explicit analytic inputs, including operator composition and compact-time Egorov estimates. The [verification guide](Verification.md) explains the assumptions for each entry and how to inspect the full types. An independent rebuild of the entire snapshot remains pending.

## Reading the proofs

Browse the [Lean source tree](Lean/src), [full declaration index](Lean/Mapping.md) and [analytic inputs](Lean/Parameters21.md). The [concordance](TheoremMap.md) uses stable manuscript labels and provides the revised TeX line numbers. The [original index](Results34.tsv) records all 159 distinct indexed declarations, including intermediate steps.

| Manuscript | Formal entry | File and line |
|---|---|---|
| Theorem 1.1 | `Helmholtz.Main.theorem_1_1_direct` | [`src/Standalone21.lean:107`](Lean/src/Standalone21.lean#L107) |
| Theorem 1.2 | `Helmholtz.Main.theorem_1_2` | [`src/WFB3FinishMain.lean:56`](Lean/src/WFB3FinishMain.lean#L56) |
| Theorem 1.3 | `Helmholtz.Instability.P1HS.Cone.theorem_1_3` | [`src/WFC3FinishMain.lean:49`](Lean/src/WFC3FinishMain.lean#L49) |
| Corollary 1.1 | `Helmholtz.Instability.P1HS.Cone.corollary_1_1` | [`src/WFC3FinishMain.lean:58`](Lean/src/WFC3FinishMain.lean#L58) |
| Combined estimates | `Helmholtz.Instability.P1HS.Cone.full_rates_21` | [`src/FullRates21.lean:54`](Lean/src/FullRates21.lean#L54) |

The [axiom audit](Axioms.tsv) covers 346 declarations. All use only standard Lean axioms. The [kernel replay record](Audit.txt) distinguishes the 54,644 declarations in the baseline from subsequent incremental checks.

## Reproducing the checks

Use Node.js 24 with tar on Windows or unzip on Linux and macOS. From the repository root, run the offline archive and index checks with

```sh
node verify.cjs
```

For a fresh Lean build, audit and kernel replay, install Elan and run

```sh
node verify.cjs full
```

The project pins Lean 4.33.0 and Mathlib. See [Verification.md](Verification.md) for prerequisites, logs and resume instructions. A successful offline check alone does not certify the Lean proofs.

Source archive SHA-256 is `abb12fd9c45b316b3d95d77ed59d786ba51f9d96cee26be8621ca4c591e7174c`.

## License and citation

The [MIT License](LICENSE) covers the original project software and its technical documentation. The manuscript is excluded. Copyright in the paper remains with its authors. See [CITATION.cff](CITATION.cff). Please cite the paper above and the repository commit used for your work.
