# Mathematical review of Sections 2–4 and Theorem 1.1

## Scope

The reference is source/main.tex, with the numbering in its 21 December local copy. The checked entry Helmholtz.Instability.P1HS.Cone.joint_plane_21 is in JointPlane21.lean. Its immediate inputs include the classical whole-plane PDE and scalar disk estimates. The three spherical inputs of this particular entry are ParametricMultiplier, LocalRemainder and HamiltonTransport for the specified realization. Additional reductions of those inputs can be checked separately using the A21Delta declarations. The theorem is conditional on named mathematical facts. Lean's axiom report tracks logical axioms and does not discharge explicit theorem arguments.

The earlier joint_concrete_21 proof, including its body references, was audited separately. The four later modules Coherent21, FlatTests21, LimitRays21 and JointPlane21, together with PlaneInterior, must have their own release checks. A source compilation and an independent kernel replay are distinct milestones.

## Main claim and quantifiers

Theorem 1.1 uses one forward map F. Theorem_1_2_physical supplies a solution on differentiable media. The argument of measured_families restricts that solution by the uniform regularity of each family. The same F enters the failure construction for Section 6, the angular kernel and the assembled paper. In Integrated21, the expressions m.increasing and m.all.stability supply IncreasingStability F and the pair PhysicalStability and Block41.Proposition41.

The positive lower bound, upper bound and prior constant are fixed before choosing observations. Every C¹ limit subject to the family bounds must be nontrapping. The C¹,¹ branch has exponents (2, 4/5, 2). The H^(5/2) branch has (5/2, 3/4, 3/2). In each tuple the first entry is the L² resolution exponent, the second the uniform noise exponent and the third the uniform resolution exponent. The moving measurement uses the penalized noise exp(σ(κ−k))δ for k ≤ κ ≤ αK. The resolution radius still uses δ. In FinishUniform, the constants precede both individual physical representatives, the pair, K, κ and δ. The full half-line and exact-data conclusions are separate fields of the derived UniformRates.

Block41.Uniform uses the smooth radial cutoff, the physical window integral and the quarter-order and negative-order remainders. The cutoff is fixed before selecting the constants. The proof in JointFamily.readings_in_experiment uses continuity on a compact positive interval for integrability and the independent representative theorem for the inequality. The raw and regularized estimates are taken from the same experiment. The auxiliary projections involving a particular phase set may be evaluated on an empty set to recover phase-independent consequences. MeasuredFamilies.increasing also specializes to a nonempty compact disk times the unit sphere.

## Comparison with the manuscript

| Item and first line | Construction and checks |
|---|---|
| Lemma 2.1, 396 | FinishCrossEarlyClosure.joint_modulus and the compact closure argument handle flatness outside the disk, first derivatives and the common local regularity. The C¹ closure is used in the flow argument. |
| Lemma 2.2, 436 | The signed smoothing and the enlarged family use fixed positive lower bounds. The physical cut operators are chosen before applying the family resolvent and synthesis bounds. The domain radius and the positive frequency floor remain explicit. |
| Lemma 2.3, 533 | The comparison and high angular-mode estimates are separate. The estimates for physical representatives are recovered via the comparison and reading lemmas. Large angular indices and the fixed spatial disk are part of the hypotheses. |
| Lemma 3.1, 573 | The full lift on the limiting family fixes D and T before the harmonic input. The argument retains the two disk radii used in the lift. |
| Lemma 3.2, 627 | SectionThree.frequency_data requires N ≥ 1 and N ≥ 16K. For k in [αK,K], the constructed density g precedes every admissible physical cut realization. The weak second-order approximation is on the disk of radius 17/16. |
| Proposition 3.3, 673 and Corollary 3.1, 735 | SectionThree.measured_continuation bounds the mean on the inner band by the observed maximum on [κ,K]. The Fourier-ball estimate retains the negative norm term. The high-resolution exponential estimate at twice the reduced radius requires the threshold J K ≤ radius K δ. |
| Proposition 4.1, 758 | Both regularity branches invoke the row estimates of their experiment. The external argument list contains neither a block bound nor a stability rate. |
| Lemma 4.2, 800 | MovingOrbit uses signed convergence and flatness to get global C¹ convergence along a common subsequence. LimitRays21 proves uniqueness for each limit and uniform convergence of both orbits on every compact set of initial points and every bounded two-sided time interval. The subsequence is chosen before these sets and time bounds. RoughSeparation bounds momentum for a spatial input on the energy window and transfers separation with half the margin. The physical kernel bound is C/h². For separated ends each fixed derivative is O(h^N) for arbitrary N. |
| Lemma 4.3, 909 | The local time representation uses the long plateau selected in the physical experiment. The cutoff is chosen before the decay order. Bounds for the local operator are tested with both input norms, with a separate estimate away from the energy window. |
| Lemma 4.4, 971 | CommonScale21 chooses the Jacobian constant before the cutoff radii and the time threshold before the two symbols. A compact support is shared across the medium pair. For each fixed derivative order and 0 < ν < 1, the common small-h range includes the Jacobian lower bound, momentum and first spatial derivative bounds, regularity of the level, both kernel identities, the uniform L² operator bound and the O(h^ν) approximation. The multiplier W² is applied to the same L² input as the principal action of Q. |
| Lemma 4.5, 1042 | FinishAMass.full_disk and total_mass distinguish the unsmoothed and smoothed rows. Both are included in the experiment before the comparison is made. |
| Lemma 4.6, 1086 | The raw annular transfer gives the unweighted physical formula. The normalized angular measure and the common time convention are retained. |
| Lemma 4.7, 1111 | The phase set is compact and excludes zero momentum. The common neighborhood sizes are chosen before the phase point and local symbols. The remaining constants may depend on the cutoffs. Both media must lie in the specified C¹ neighborhood. |
| Lemma 4.8, 1211 | The finite long-time plan includes the positive sum on the required compact base and annulus, a common ordering gap and the momentum cutoff. The proof uses the same measured experiment and spatial plateau. |
| Lemma 4.9, 1253 | The rate argument uses the indexed graph iteration via HourAAuxiliary.auxiliary_from_graph. The strict oscillation versus step-size inequality is retained. |

## Classical parameters and application checks

* HourDBand.ClassicalFacts specifies Nicholson, the Hankel relations and recurrence, Graf, the free Green kernel, interior Poisson regularity, the outgoing Hankel condition, exterior modes, disk extension, disk algebra, the classical Green identity and homogeneous uniqueness. The profile H is shared with the LAP, Hankel and measured constructions. The fields are accessible in the declaration and need to be read in addition to any printed axiom list.
* SurfaceTheorem concerns curve shortening on a smooth positive flat-at-infinity metric, with an embedded initial curve of the specified speed. SignedCollar concerns the smooth running family. SmoothComposition is the H^(5/2) composition theorem on an open range, with the value at zero fixed. The physical family and its rough-limit flow are constructed downstream.
* WeakFourier fixes the pairing on Schwartz tests, BinaryTaylor provides product and adjoint estimates, and TestGarding supplies the positivity estimate. Realize_left gives one left quantizer Q. Transfer of the calculus and the separate pointwise comparison in principal_same_quantizer use this same Q.
* The scalar Green representation, positive self-adjoint spectral representation, finite speed, free limiting absorption, interior Laplacian estimates and local embedding are separate general inputs. In particular the Laplacian estimate increases the local order by two and the pointwise embedding requires j+1 < n. The family-dependent constants and the separated kernels are results.
* The disk Weyl action A used in Section 6 and the left quantizer Q in Section 4 have different spaces and quantization conventions. They do not require a literal type equality. Within the disk calculation all masked operators use A. Within the short-time calculation the multiplier action and the principal symbol use Q.

## Evidence boundary

Section24Paths.tsv records shortest body-reference paths from selected roots in the checked Joined.tsv snapshot. At joint_concrete_21 the traversal reaches 36,971 project declarations including the root. The rates_in_experiment subgraph reaches 11,694, common_observation reaches 11,081 and frequency_data reaches 4,886. These sets overlap. They are not counts of independent assumptions or of mathematical conclusions. The block and rate projections use c11_block and sobolev_block. The stronger rough_decay, short_action and common_scale projections are companion results. Their presence at the outer entry does not establish that the rate projection uses each of those declarations. Direct historical name matches and alternative proof paths should be reported separately.

All claims here concern checked formal statements under their displayed assumptions. The independent release ledger is authoritative for the particular source hashes, imports, replay and package contents.

