# The index and the actual derivations

The eight proof-body traversals in the 3,636-module snapshot reach at least one original indexed name for 27 of the 34 manuscript rows. The remaining seven rows have source declarations and checked types. The distinction matters because an independent lemma, a stronger version of a lemma and the version used in an estimate can have different names.

The links below identify the checked source relationships. A link alone makes no assertion that every main result uses the named theorem. The exact lists for each root are in [ProofPaths.tsv](ProofPaths.tsv).

| Manuscript result | Source comparison | Scope |
|---|---|---|
| Lemma 2.3 | [The measured estimate](src/FinishCrossEarlyBand.lean#L38) invokes [measured_comparison](src/CnMeasuredComparison.lean#L64), as does [near_uniform](src/NearUniform.lean#L23). | A lower bound on the frequency is fixed first. The high-mode estimate has its own restrictions on the exterior radius and angular frequency. A call to the comparison alone need not invoke the high-mode statement. |
| Lemma 3.2 | Compare [the indexed operator approximation](src/FinishCrossEarlyBand.lean#L115) with [the transfer argument](src/PhysicalReadings.lean#L101) and [simultaneous_density](src/SharedDensity.lean#L30). | The latter chooses one density before the eligible realization and radius greater than 17/16. The band floor is positive, and the truncation order is at least 16 times the upper frequency. |
| Lemma 4.4 | Compare [the indexed short-time lemma](src/FinishAShort.lean#L85) with [the short action on the physical experiment](src/PhysicalRays.lean). | The joint family statement reaches short_action. Its rates calculation has a separate derivation. Returning two estimates together does not make either a dependency of the other. |
| Lemma 4.9 | [uniform_kernel_iteration](src/Helmholtz/UniformKernelIteration.lean#L93) has an explicit use in [LongChain](src/Helmholtz/LongChain.lean#L153). | The potential increment times the iteration count must strictly exceed the oscillation. The family version separates the leading constant from the requested remainder order. A local use in LongChain does not prove reachability from the combined statement. |
| Lemma 5.8 | [three_terms_exact](src/TerminalLower.lean#L1674) uses [physical_tail_small](src/HourAnnular.lean#L78). The [general exponent statement](src/TerminalLower.lean#L888) is separate. | The optimality proof here uses the exponent of the small class. The general statement covers additional regularities. |
| Lemma 5.9 | [The concentration term](src/TerminalLower.lean#L1692) uses [lemma_5_9_affine](src/P1S5Affine59.lean#L21) and [affine_disk_direct](src/TerminalLower.lean#L489). Compare [the measurable version](src/TerminalLower.lean#L1612) and [the original indexed entry](src/FinishCrossSharpSamples.lean#L70). | The affine specialization feeds the estimate. The measurable strengthening records the actual violation set after the decay order has been fixed. |
| Lemma B.1 | [The nontrivial witness](src/FinishCrossGeometryTravel.lean#L21) and [finite_area_goal](src/FiniteAreaProof.lean#L32) both invoke [constructed_area](src/FiniteAreaProof.lean#L23). | The construction and its packaged conclusions are distinct proof nodes. Check nontriviality, the Fourier cone, strip width and derivative bounds in addition to finite area. |

The historical index is retained unchanged so that changes to the main derivation remain visible.
## Additional checks on the physical branches

[ProofEdges.tsv](ProofEdges.tsv) records eight proof paths for the seven rows. The incremental inspection verifies all 40 distinct edges by checking each referenced constant in the preceding declaration body. The paths establish syntactic use. They do not assert equality of different formulations.

- Lemma 2.3 enters the physical rates through the comparison inside the paper rate estimate.
- The measured family argument for Lemma 3.2 reaches the original intrinsic Graf declaration through the common density construction. This path appears after the first eight traversals.
- For Lemma 4.4, the short action returned with the experiment and the short action used by the high-frequency estimate have different qualified names. The [passage estimate](src/NextA3Passage.lean) uses the long-time bound, which reaches the latter through its rapid decay proof.
- The physical block estimate applies [collection](src/NextA3Collect.lean#L48), [patch assembly](src/HourAEntry.lean#L67) and [the auxiliary estimate](src/HourAAuxiliary.lean#L88). The [indexed graph iteration](src/EscapeIteration.lean#L131) requires the upper minus lower potential bound to be strictly smaller than the iteration count times the increment.
- The two lower-bound paths reach the specialized tail and affine concentration results through the three-term estimate. The proof of the sharp observations reaches the constructed area witness through the physical pair construction.
## Sections 5 and 6

[SectionPaths.tsv](SectionPaths.tsv) lists 32 paths for two Section 5 entry points and 74 paths for the instability argument. They were extracted from a project graph of 37,102 declarations. There are 92 distinct body edges in these paths. Together with the paths in the preceding section, the Lean check verifies 121 distinct body edges. A path of length zero identifies its own root.

The spherical phase calculation reaches strip_phase. The fixed-background construction uses choose_order and fixed_levels. The varying-background compactness argument and the fixed-background argument quantify over different witnesses. The common physical representative enters the diagram through the joint observation statements.

## Each manuscript result in the integrated proof

The integrated proof reaches 83 of the 159 original declarations. At least one indexed declaration is reachable in 28 of the 34 rows. Lemma 3.2 accounts for the change from the earlier 27 rows. Both SectionThree.operator_approximation and Comparison.lemma_3_2_intrinsic occur in the new derivation. The six rows without an indexed match have explicit [alternative paths](ProofEdges.tsv). The table gives syntactic reachability through declaration bodies, including types that occur inside a proof term. It does not certify the applicability of every analytic hypothesis.

| Row | Result | Manuscript lines | Reached / indexed |
|---:|---|---|---:|
| 1 | Theorem 1.1 | 193–214 | 10 / 15 |
| 2 | Theorem 1.2 | 254–277 | 5 / 11 |
| 3 | Theorem 1.3 | 298–322 | 8 / 15 |
| 4 | Corollary 1.1 | 337–347 | 6 / 10 |
| 5 | Lemma 2.1 and Appendix A | 396–404 | 3 / 6 |
| 6 | Lemma 2.2 | 436–443 | 2 / 5 |
| 7 | Lemma 2.3 | 533–536 | 0 / 3 |
| 8 | Lemma 3.1 | 573–582 | 3 / 4 |
| 9 | Lemma 3.2 | 627–635 | 2 / 4 |
| 10 | Proposition 3.3 | 673–679 | 4 / 6 |
| 11 | Corollary 3.1 | 735–741 | 3 / 6 |
| 12 | Proposition 4.1 | 758–767 | 5 / 5 |
| 13 | Lemma 4.2 | 800–806 | 3 / 6 |
| 14 | Lemma 4.3 | 909–917 | 5 / 7 |
| 15 | Lemma 4.4 | 971–985 | 0 / 5 |
| 16 | Lemma 4.5 | 1042–1048 | 2 / 4 |
| 17 | Lemma 4.6 | 1086–1094 | 6 / 9 |
| 18 | Lemma 4.7 | 1111–1119 | 5 / 9 |
| 19 | Lemma 4.8 | 1211–1220 | 6 / 9 |
| 20 | Lemma 4.9 | 1253–1265 | 0 / 1 |
| 21 | Lemma 5.1 | 1449–1458 | 1 / 3 |
| 22 | Lemma 5.2 | 1483–1497 | 2 / 5 |
| 23 | Lemma 5.3 | 1561–1568 | 1 / 3 |
| 24 | Lemma 5.4 | 1587–1599 | 1 / 4 |
| 25 | Lemma 5.5 | 1629–1635 | 1 / 4 |
| 26 | Lemma 5.6 | 1751–1760 | 2 / 5 |
| 27 | Lemma 5.7 | 1852–1864 | 2 / 5 |
| 28 | Lemma 5.8 | 2037–2044 | 0 / 4 |
| 29 | Lemma 5.9 | 2084–2095 | 0 / 3 |
| 30 | Lemma 6.1 | 2256–2262 | 1 / 1 |
| 31 | Lemma 6.2 | 2298–2304 | 6 / 8 |
| 32 | Lemma 6.3 | 2511–2517 | 5 / 8 |
| 33 | Lemma B.1 | 2844–2857 | 0 / 2 |
| 34 | Lemma B.2 | 2953–2968 | 1 / 5 |

[Measured families](src/Map21.lean#L71) packages Evaluation.rough_decay and Evaluation.short_action alongside rates_in_experiment. The latter reaches Stone.Sc.short_action through the long-time estimates. Traversal of the 11,694 local declarations reachable from the rate calculation does not find either Evaluation result. The [rate witnesses](RatesPaths.tsv) and [integrated body paths](BodyRoutes.tsv) give explicit chains.

The active graph traverses 36,812 local declarations from integrated_results_21 and 14,368 from measured_families. Each of the 265 distinct direct references in the test is checked in the body of its parent declaration. Section 5 and 6 paths retain the roots specified in [their own table](SectionPaths.tsv).
