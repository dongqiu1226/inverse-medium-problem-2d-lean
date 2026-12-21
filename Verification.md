# What the Lean development proves

The [manuscript index](TheoremMap.md) locates all 34 results. The following entries are a shorter route to the main arguments. In these paths, the starting directory is the root of the extracted LeanSource.zip.

| Result | Lean declaration | Source | What to check |
|---|---|---|---|
| Theorem 1.1 | `Helmholtz.Main.theorem_1_1_direct` | `src/Standalone21.lean:107` | Check both prior classes and the error term for a moving frequency window. |
| Theorem 1.2 | `Helmholtz.Main.theorem_1_2` | `src/WFB3FinishMain.lean:56` | The optical and travel-time inputs enter the two norms and the sharpness comparison. |
| Theorem 1.3 | `Helmholtz.Instability.P1HS.Cone.theorem_1_3` | `src/WFC3FinishMain.lean:49` | The family and pairs must work simultaneously across the stated scales. |
| Corollary 1.1 | `Helmholtz.Instability.P1HS.Cone.corollary_1_1` | `src/WFC3FinishMain.lean:58` | The background may depend on the prescribed parameters but is fixed before the window exponent is chosen. |
| Combined estimates | `Helmholtz.Instability.P1HS.Cone.full_rates_21` | `src/FullRates21.lean:54` | A single forward map is selected across the estimates. See `Parameters21.md` for the full list of inputs. |

## Logical axioms and mathematical hypotheses

The [axiom table](Axioms.tsv) records 346 archived declarations. Of these, 345 use `propext`, `Classical.choice` and `Quot.sound`. One uses only `propext` and `Quot.sound`. The table includes the five entries above. It describes logical dependencies. An analytic assumption passed as a theorem argument does not appear in this list.

For example, the combined estimate assumes compact spectral action, a finite-cover operator composition estimate and compact-time Egorov estimates. It also uses geometric, spectral and PDE inputs. The declarations have different hypotheses. Inspect the exact type in `types.json.gz` and compare it with the paper before using a result. The index alone does not establish equivalence of the statements.

## Reproduce the checks

Use Node.js 24 with tar on Windows or unzip on Linux and macOS from the repository root. The first command needs no Lean installation. It verifies the archive digest, extracts a temporary copy, checks the module hashes and archived proof paths, and compares the public tables with their archived versions.

```sh
node verify.cjs
```

A fresh Lean build needs Elan with the pinned Lean 4.33.0 toolchain, network access to the dependencies and enough disk space for Mathlib and the project objects. Mathlib is pinned at `db584cd6d46c92f209a44c0f1c829460d327499d`. The default is one worker. From a fresh checkout run

```sh
node verify.cjs full
```

The command builds in `.lean-rebuild` and runs the Lean audit, proof trace and kernel replay. Inspect `audit.log`, `trace.log` and `replay.log` there. For an interrupted local run with unchanged inputs and trusted build artifacts, use `node verify.cjs resume`. A resumed run is not an independent clean build.

The [audit record](Audit.txt) distinguishes the baseline replay from incremental passes. Do not add their counts because declarations can overlap. The baseline had 54,644 distinct replayed declarations. A full independent rebuild of the combined release remains unconfirmed. No end-to-end runtime or peak memory figure is claimed.
