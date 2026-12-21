# Paper results and Lean declarations

The 34 entries below cover 159 distinct indexed declarations. Several entries share declarations. The order and manuscript line ranges follow the paper index. Source links point to declaration headers in this source tree. A declaration can establish an intermediate step or a conditional implication. The links alone do not establish all the hypotheses of the paper result.

The machine-readable [index](Results34.tsv) lists names and locations in matching order. Use the full name to look up the type and transitive axioms in the audit. For external inputs see [External.md](External.md).

## 1. Theorem 1.1

Manuscript lines 193–214 · `thm:stability`

For fixed and moving frequency windows the triples of exponents for the two priors are (2, 4/5, 2) and (5/2, 3/4, 3/2). Only the leading error term changes to the exponential penalty when the lower endpoint moves. The radius Q stays fixed.

**Scope.** Paper.physical_nontrapping uses the nontrapping field of Paper. Follow theorem_1_1_physical and the derivation of the common forward map to check the constants before either representative is chosen.

- [`Helmholtz.Main.Paper.physical_nontrapping`](src/FinishCrossMain.lean#L126)
- [`Helmholtz.Main.family_c11`](src/FinishCrossMain.lean#L114)
- [`Helmholtz.Main.prior_c11`](src/FinishCrossMain.lean#L28)
- [`Helmholtz.Main.prior_h52`](src/FinishCrossMain.lean#L72)
- [`Helmholtz.Main.physical_errors`](src/FinishCrossMain.lean#L79)
- [`Helmholtz.Instability.P1HS.Cone.section_one_results`](src/FinishPaper.lean#L81)
- [`Helmholtz.Main.theorem_1_1_physical`](src/FinishAStability.lean#L25)
- [`Helmholtz.Main.PaperRates.fixed`](src/FinishARates.lean#L36)
- [`Helmholtz.Main.PaperRates.moving`](src/FinishARates.lean#L45)
- [`Helmholtz.Main.Paper.uniform_nontrapping`](src/FinishUniform.lean#L119)
- [`Helmholtz.Instability.P1HS.Cone.unified_results`](src/UnifiedPaper.lean#L51)
- [`Helmholtz.Main.Unified.window`](src/UnifiedObservations.lean#L76)
- [`Helmholtz.Main.Paper.compare_readings`](src/UnifiedData.lean#L35)
- [`Helmholtz.Main.Paper.compact_window`](src/UnifiedData.lean#L48)
- [`Helmholtz.Main.Paper.plane_readings`](src/UnifiedObservations.lean#L35)

## 2. Theorem 1.2

Manuscript lines 254–277 · `thm:simple`

The single-frequency and mean-error estimates concern both norms. Sharpness at a single frequency uses the exponential lower threshold on the error. The whole-band comparison extends below it.

**Scope.** The declaration theorem_1_2 uses optical and travel-time inputs. Check the endpoint regularity, the common constants and the separate witnesses for the two norms. A lower bound alone cannot establish both comparisons.

- [`Helmholtz.Main.Paper.independent_costs`](src/FinishCrossBothCosts.lean#L39)
- [`Helmholtz.Main.Paper.sharp_observations`](src/FinishCrossBothCosts.lean#L92)
- [`Helmholtz.Main.Paper.optimal_pairs`](src/FinishCrossSharpOptimal.lean#L92)
- [`Helmholtz.Main.Paper.precise_band`](src/FinishCrossSharpOptimal.lean#L187)
- [`Helmholtz.Instability.P1HS.Cone.section_one_results`](src/FinishPaper.lean#L81)
- [`Helmholtz.Main.theorem_1_2`](src/WFB3FinishMain.lean#L56)
- [`Helmholtz.Main.simple_part`](src/WFB3FinishMain.lean#L74)
- [`Helmholtz.Main.Paper.optimality`](src/WFB3FinishModulus.lean#L53)
- [`Helmholtz.Instability.P1HS.Cone.unified_results`](src/UnifiedPaper.lean#L51)
- [`Helmholtz.Main.Paper.compare_readings`](src/UnifiedData.lean#L35)
- [`Helmholtz.Main.Paper.plane_readings`](src/UnifiedObservations.lean#L35)

## 3. Theorem 1.3

Manuscript lines 298–322 · `thm:critical`

One compact family and one choice of pairs must work for all positive p and D and every beta in (0,1). The conclusion includes conjugate points, embedded escaping rays and a quantitative detection window at a subpolynomial scale.

**Scope.** The all_scales projection uses Paper, ClassicalFacts and CoreOptics. Check how the physical scattering data, compact family and detection window are linked to the same pairs.

- [`Helmholtz.Main.Paper.all_scales`](src/WFC3FinishAllScales.lean#L44)
- [`Helmholtz.Main.OpticalAudit.geometry`](src/WFC3FinishGeodesics.lean#L101)
- [`Helmholtz.Main.OpticalAudit.compact_escape`](src/WFC3FinishGeodesics.lean#L116)
- [`Helmholtz.Main.OpticalAudit.jacobi`](src/WFC3FinishJacobi.lean#L103)
- [`Helmholtz.Main.OpticalAudit.regular`](src/WFC3FinishUniformJets.lean#L80)
- [`Helmholtz.Instability.P1HS.Cone.section_one_results`](src/FinishPaper.lean#L81)
- [`Helmholtz.Instability.P1HS.Cone.theorem_1_3`](src/WFC3FinishMain.lean#L49)
- [`Helmholtz.Main.Paper.instability`](src/WFC3FinishWitness.lean#L97)
- [`Helmholtz.Main.Paper.obstruction`](src/WFC3FinishWitness.lean#L52)
- [`Helmholtz.Main.WindowObstruction.dyadic`](src/WFC3FinishWitness.lean#L84)
- [`Helmholtz.Instability.P1HS.Cone.unified_results`](src/UnifiedPaper.lean#L51)
- [`Helmholtz.Main.Unified.window`](src/UnifiedObservations.lean#L76)
- [`Helmholtz.Main.Angular.Reads.hs_error`](src/UnifiedScattering.lean#L64)
- [`Helmholtz.Main.pair_readings`](src/UnifiedObservations.lean#L52)
- [`Helmholtz.Instability.P1HS.Cone.Manuscript.matrix_of_profile`](src/UnifiedLens.lean#L38)

## 4. Corollary 1.1

Manuscript lines 337–347 · `cor:fixed`

Choose the background and pairs after fixing epsilon, p and theta, before choosing beta. All metrics have conjugate points and the pairs converge smoothly to the background.

**Scope.** Check the nonzero Jacobi fields and uniform control of every derivative on the whole plane. The varying-background conclusion of Theorem 1.3 alone does not supply this quantifier order.

- [`Helmholtz.Main.Paper.section_one`](src/FinishConsequences.lean#L51)
- [`Helmholtz.Main.OpticalAudit.focal`](src/WFC3FinishUniformJets.lean#L89)
- [`Helmholtz.Main.OpticalAudit.uniform_jets`](src/WFC3FinishUniformJets.lean#L58)
- [`Helmholtz.Main.OpticalAudit.jet_bound`](src/WFC3FinishUniformJets.lean#L31)
- [`Helmholtz.Instability.P1HS.Cone.section_one_results`](src/FinishPaper.lean#L81)
- [`Helmholtz.Instability.P1HS.Cone.corollary_1_1`](src/WFC3FinishMain.lean#L58)
- [`Helmholtz.Main.Paper.fixed_background`](src/WFC3FinishWitness.lean#L138)
- [`Helmholtz.Instability.P1HS.Cone.unified_results`](src/UnifiedPaper.lean#L51)
- [`Helmholtz.Main.Unified.window`](src/UnifiedObservations.lean#L76)
- [`Helmholtz.Main.pair_readings`](src/UnifiedObservations.lean#L52)

## 5. Lemma 2.1 and Appendix A

Manuscript lines 396–404 · `lem:convex`

The flow is unique and continuous in the data and coefficient on bounded time intervals. A nontrapping metric admits a strictly convex potential on each specified disk, valid in a C¹ neighborhood.

**Scope.** The family theorem takes CoreOptics. Check closure under both priors, the neighborhood for each radius and the shortening and collar hypotheses used for the potential.

- [`Helmholtz.Main.SectionTwo.lemma_2_1_family`](src/FinishCrossEarlyClosure.lean#L90)
- [`Helmholtz.Main.SectionTwo.closure_no_reverse`](src/FinishCrossEarlyRays.lean#L114)
- [`Helmholtz.Main.SectionTwo.uniform_escape`](src/FinishCrossEarlyRays.lean#L126)
- [`Helmholtz.Main.SectionTwo.optical_separation`](src/FinishCrossEarlyRays.lean#L53)
- [`Helmholtz.Main.SectionTwo.flow`](src/FinishADirect.lean#L21)
- [`Helmholtz.Concentration.Shortening.Rounding.Coarse.lemma_2_1`](src/CnGeodesicTheorem.lean#L53)

## 6. Lemma 2.2

Manuscript lines 436–443 · `lem:direct`

For any fixed positive frequency floor, the cutoff resolvent and the incident-field operator satisfy uniform bounds of orders k⁻¹ and k⁻¹ᐟ².

**Scope.** The family route uses CoreOptics, ClassicalFacts and BesselNormalization. Track the fixed source disk, the support of the smoothing measure and a common range for the closure and smoothed coefficients.

- [`Helmholtz.Main.SectionTwo.lemma_2_2_family`](src/FinishCrossEarlyClosure.lean#L176)
- [`Helmholtz.Main.SectionTwo.observed_cut`](src/FinishCrossEarlyBand.lean#L57)
- [`Helmholtz.Main.SectionTwo.cuts`](src/FinishADirect.lean#L61)
- [`Helmholtz.Main.SectionTwo.bounded`](src/FinishADirect.lean#L30)
- [`Helmholtz.WaveWindow.Control.lemma_2_2`](src/WaResolvent.lean#L26)

## 7. Lemma 2.3

Manuscript lines 533–536 · `lem:comparison`

Near-field error bounds far-field error. Angular coefficients of the normalized free kernel decay to every order beyond the angular threshold ak with 1 < a < b.

**Scope.** The measured statement takes ClassicalFacts and relates actual data through NearData. Check the same arc length measure, the positive frequency floor and uniformity over the unit disk.

- [`Helmholtz.Main.SectionTwo.lemma_2_3_measured`](src/FinishCrossEarlyBand.lean#L38)
- [`Helmholtz.Main.SectionTwo.comparison`](src/FinishADirect.lean#L73)
- [`Helmholtz.Direct.Comparison.lemma_2_3`](src/CnComparisonTheorem.lean#L38)

## 8. Lemma 3.1

Manuscript lines 573–582 · `lem:entire`

Harmonic L² data on the disk of radius 7 lift to an entire H²-valued solution on the disk of radius 6. The lift recovers the data at zero and has a cubic growth factor times an exponential in the imaginary part.

**Scope.** The joint family argument passes through cutoff estimates. Check the weak equation and the graph lift, with constants independent of the medium and initial data.

- [`Helmholtz.Main.SectionThree.closure_to_data`](src/FinishCrossEarlyBand.lean#L208)
- [`Helmholtz.Main.SectionThree.estimates`](src/FinishAContinuation.lean#L36)
- [`Helmholtz.WFA2.entire_from_tests`](src/WFA2Lift.lean#L52)
- [`Helmholtz.Direct.Comparison.graph_lift`](src/CnEntireGraph.lean#L24)

## 9. Lemma 3.2

Manuscript lines 627–635 · `lem:graf`

For integer N at least max(1,16K), a total field approximates the lift on the disk of radius 17/16. The density cost grows exponentially in P_K(N) and the error decays exponentially in N.

**Scope.** The physical route takes the family geometry and normalized free-field inputs. Check that the approximation uses the actual solution operator throughout the real band.

- [`Helmholtz.Main.SectionThree.physical`](src/FinishCrossEarlyBand.lean#L227)
- [`Helmholtz.Main.SectionThree.operator_approximation`](src/FinishCrossEarlyBand.lean#L115)
- [`Helmholtz.Main.SectionThree.estimates`](src/FinishAContinuation.lean#L36)
- [`Helmholtz.Direct.Comparison.lemma_3_2_intrinsic`](src/CnIntrinsicGraf.lean#L28)

## 10. Proposition 3.3

Manuscript lines 673–679 · `prop:fourierball`

The half-order Fourier quantity on a ball of radius cN is bounded by an amplified mean observation error and an exponentially small multiple of the negative half-order norm.

**Scope.** The observed statement includes FixedIncident and ExteriorExpansion. Check their derivations and the choice of the threshold constant before the medium pair and N.

- [`Helmholtz.Main.SectionThree.observed`](src/FinishCrossEarlyBand.lean#L262)
- [`Helmholtz.Main.SectionThree.closure_to_data`](src/FinishCrossEarlyBand.lean#L208)
- [`Helmholtz.Main.SectionThree.measured`](src/FinishCrossEarlyBand.lean#L87)
- [`Helmholtz.Main.SectionThree.estimates`](src/FinishAContinuation.lean#L36)
- [`Helmholtz.Direct.Comparison.proposition_3_3`](src/CnProposition.lean#L36)
- [`Helmholtz.Main.Paper.plane_readings`](src/UnifiedObservations.lean#L35)

## 11. Corollary 3.1

Manuscript lines 735–741 · `cor:small`

Under the mean-error bound and Q ≥ BK, the half-order Fourier quantity at radius 2cQ decays exponentially in Q.

**Scope.** Check the integer rounding from Proposition 3.3, positivity of both exponential constants and use of the same observation interval in ObservedBand.

- [`Helmholtz.Main.SectionThree.observed`](src/FinishCrossEarlyBand.lean#L262)
- [`Helmholtz.Main.SectionThree.closure_to_data`](src/FinishCrossEarlyBand.lean#L208)
- [`Helmholtz.Main.SectionThree.physical`](src/FinishCrossEarlyBand.lean#L227)
- [`Helmholtz.Main.SectionThree.estimates`](src/FinishAContinuation.lean#L36)
- [`Helmholtz.Direct.Comparison.corollary_3_1`](src/CnCorollary.lean#L35)
- [`Helmholtz.Main.Paper.plane_readings`](src/UnifiedObservations.lean#L35)

## 12. Proposition 4.1

Manuscript lines 758–767 · `prop:block`

An annular Fourier multiplier is controlled by the square-integrated physical error on a comparable frequency window, a quarter-order Fourier term and a negative half-order norm. The integral carries an inner factor h and the bound an outer factor √h.

**Scope.** Paper.physical_blocks assumes Paper. Check the independent construction of the multiplier and window, the three scales h/2, h and 2h and uniformity before selection of the pair.

- [`Helmholtz.Main.Paper.physical_blocks`](src/FinishCrossBlock.lean#L32)
- [`Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.Rules.reduce`](src/FinishCrossStatic.lean#L151)
- [`Helmholtz.Main.PaperRates.proposition_4_1`](src/FinishARates.lean#L79)
- [`Helmholtz.Nontrapping.ShellGain.Annulus.general`](src/FinishABlocks.lean#L71)
- [`Helmholtz.Main.Paper.compare_readings`](src/UnifiedData.lean#L35)

## 13. Lemma 4.2

Manuscript lines 800–806 · `lem:prop`

The spectrally localized propagator has a two-dimensional kernel bound of order h⁻² and rapid decay off the flow relation for bounded times. Separation holds on enlarged supports and either end may use a spatial cutoff.

**Scope.** The complex profile route assumes rules for a quantizer, interior estimates and uniqueness of positive-energy limit trajectories. Check that one actual flow is chosen before the cutoffs and that the derivative costs remain uniform.

- [`Helmholtz.Main.Evaluation.ComplexProfile.lemma_4_2_complex`](src/FinishCrossStaticProfile.lean#L112)
- [`Helmholtz.Main.Evaluation.lemma_4_2_general`](src/FinishCrossPropagation.lean#L34)
- [`Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.Rules.reduce`](src/FinishCrossStatic.lean#L151)
- [`Helmholtz.Main.Evaluation.lemma_4_2`](src/FinishAPropagation.lean#L68)
- [`Helmholtz.P1S4Global.rapid`](src/Helmholtz/P1S4Global.lean#L27)
- [`Helmholtz.P1S4Resolvent.uncut`](src/Helmholtz/P1S4WaveCFC.lean#L41)

## 14. Lemma 4.3

Manuscript lines 909–917 · `lem:time`

A common real even time cutoff gives the on-band spectral representation with a rapidly decreasing local error and weighted decay off the energy neighborhood.

**Scope.** The statement on Experiment relies on its fields. Verify that the plateau covers the needed time interval for all smoothed coefficients before the derivative and decay orders are specified.

- [`Helmholtz.Nontrapping.ShellGain.Arc.Experiment.lemma_4_3`](src/FinishAUniformTime.lean#L22)
- [`Helmholtz.Nontrapping.ShellGain.Arc.lemmas_4_3_and_4_8`](src/FinishCrossPropagation.lean#L72)
- [`Helmholtz.Nontrapping.ShellGain.Arc.Experiment.lemma_4_3_kernel`](src/FinishADiskFamily.lean#L121)
- [`Helmholtz.Main.Evaluation.all_real_orders`](src/FinishADiskFamily.lean#L58)
- [`Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap.shared_clock`](src/HourSharedClock.lean#L76)
- [`Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap.physical_window`](src/HourTerminalWindow.lean#L82)
- [`Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap.field_tail`](src/HourWindowTail.lean#L19)

## 15. Lemma 4.4

Manuscript lines 971–985 · `lem:short`

Short-time operators are uniformly L² bounded. With the identity on the second side, the coarea symbol and spatial cutoff give an operator error of order h^nu for each 0 < nu < 1.

**Scope.** Check the Calculus and Motion inputs, conjugations for complex symbols, common time scale, momentum derivatives and the first spatial derivative of the symbol.

- [`Helmholtz.Nontrapping.ShellGain.Early.lemma_4_4`](src/FinishAShort.lean#L85)
- [`Helmholtz.Nontrapping.ShellGain.Early.CutoffExtension.lemma_4_4_complex`](src/FinishCrossStaticComplex.lean#L145)
- [`Helmholtz.Nontrapping.ShellGain.Early.CutoffExtension.real_case`](src/FinishCrossStaticComplex.lean#L131)
- [`Helmholtz.P1S4Moving.Calculus.short`](src/Helmholtz/P1S4StaticUse.lean#L54)
- [`Helmholtz.P1S4Actual.short_one`](src/Helmholtz/P1S4ShortOne.lean#L16)

## 16. Lemma 4.5

Manuscript lines 1042–1048 · `lem:smooth`

On a fixed observation disk and a positive compact band for hk, the angular integral of the squared total field has a uniform bound for the original and smoothed media.

**Scope.** The normalized statement uses FullDiskRows. Trace its construction and the conversion to physical arc length for the same observation operator in both cases.

- [`Helmholtz.Nontrapping.ShellGain.Arc.FullDiskRows.normalized`](src/FinishAMass.lean#L36)
- [`Helmholtz.Nontrapping.ShellGain.Measured.common_observation`](src/FinishCrossObservation.lean#L27)
- [`Helmholtz.Nontrapping.ShellGain.Arc.lemma_4_5`](src/FinishAMass.lean#L97)
- [`Helmholtz.Nontrapping.ShellGain.Arc.Experiment.full_disk`](src/FinishAMass.lean#L68)

## 17. Lemma 4.6

Manuscript lines 1086–1094 · `lem:gram`

For small phase-space supports satisfying the angle condition the weighted observation operator has norm O(h). A second such pair gives uniform bounds on both cross operators.

**Scope.** Check the distinction between weighted and unweighted operators, the prescribed positive energy band and the same-point angle hypothesis in the Gram argument.

- [`Helmholtz.Nontrapping.ShellGain.Measured.ComplexGram.Unweighted.literal`](src/FinishCrossAnnulusRaw.lean#L133)
- [`Helmholtz.Nontrapping.ShellGain.Measured.common_observation`](src/FinishCrossObservation.lean#L27)
- [`Helmholtz.Nontrapping.ShellGain.Measured.ComplexGram.lemma_4_6_band`](src/FinishCrossAnnulusBand.lean#L116)
- [`Helmholtz.Nontrapping.ShellGain.Measured.ComplexGram.lemma_4_6_paper`](src/FinishDPhysical.lean#L93)
- [`Helmholtz.Nontrapping.ShellGain.Measured.lemma_4_6_physical`](src/FinishDCross.lean#L96)
- [`Helmholtz.Nontrapping.ShellGain.Measured.MeasuredFamily.joint`](src/FinishDCross.lean#L60)
- [`Helmholtz.Nontrapping.ShellGain.Measured.ComplexGram.lemma_4_6_complex`](src/FinishDComplex.lean#L119)
- [`Helmholtz.Nontrapping.ShellGain.Arc.Experiment.lemma_4_6`](src/FinishDGramFamily.lean#L85)
- [`Helmholtz.Nontrapping.ShellGain.Late.gram_of_diagonal`](src/FinishDGram.lean#L67)

## 18. Lemma 4.7

Manuscript lines 1111–1119 · `lem:measured`

For nearby media and a nonzero reference momentum, the measured operator acts on the contrast divided by the square root of the product of the smoothed coefficients. The bound includes the quarter-derivative loss.

**Scope.** Check the family inputs, including ScalarTaylor in the indexed route, and the common neighborhood radii on compact phase sets. The two complex symbols can be chosen independently.

- [`Helmholtz.Nontrapping.ShellGain.Measured.lemma_4_7`](src/FinishDMeasured.lean#L1135)
- [`Helmholtz.Nontrapping.ShellGain.Measured.common_observation`](src/FinishCrossObservation.lean#L27)
- [`Helmholtz.Nontrapping.ShellGain.Measured.lemmas_4_6_to_8`](src/FinishCrossAnnulus.lean#L219)
- [`Helmholtz.Nontrapping.ShellGain.Measured.lemma_4_7_paper`](src/FinishDMeasured.lean#L1766)
- [`Helmholtz.Nontrapping.ShellGain.Measured.PaperFamily.for_profile`](src/FinishDMeasured.lean#L1846)
- [`Helmholtz.Nontrapping.ShellGain.Measured.PaperAt.samples`](src/FinishDMeasured.lean#L1827)
- [`Helmholtz.Nontrapping.ShellGain.Measured.lemma_4_7_complex`](src/FinishDMeasured.lean#L1453)
- [`Helmholtz.Nontrapping.ShellGain.Measured.lemma_4_7_experiment`](src/FinishDMeasured.lean#L940)
- [`Helmholtz.Nontrapping.ShellGain.Measured.mixed`](src/FinishDMeasured.lean#L146)

## 19. Lemma 4.8

Manuscript lines 1211–1220 · `lem:long`

A finite positive covering of the annulus gives long-time operators with a common potential increment and a common frequency cutoff. Their kernels decay rapidly outside the ordered region.

**Scope.** The family route uses Analytical. Check the time plateau, orientation of the potential inequality, the factor of two in the increment and uniformity in the neighborhood of each reference medium.

- [`Helmholtz.Nontrapping.ShellGain.Arc.lemma_4_8`](src/FinishDLong.lean#L64)
- [`Helmholtz.Nontrapping.ShellGain.Arc.lemma_4_8_paper`](src/FinishCrossAnnulus.lean#L157)
- [`Helmholtz.Nontrapping.ShellGain.Arc.pinned_plan`](src/FinishCrossAnnulusCentre.lean#L91)
- [`Helmholtz.Nontrapping.ShellGain.Late.LongJets.literal`](src/FinishCrossAnnulusLiteral.lean#L74)
- [`Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap.shared_plateau`](src/FinishCrossAnnulus.lean#L22)
- [`Helmholtz.Nontrapping.ShellGain.Measured.common_observation`](src/FinishCrossObservation.lean#L27)
- [`Helmholtz.Nontrapping.ShellGain.Arc.lemmas_4_3_and_4_8`](src/FinishCrossPropagation.lean#L72)
- [`Helmholtz.Nontrapping.ShellGain.Late.Stage.rapid_annulus`](src/FinishDLongLocalization.lean#L42)
- [`Helmholtz.Nontrapping.ShellGain.Late.exact_product_path`](src/FinishDLongSpectral.lean#L70)

## 20. Lemma 4.9

Manuscript lines 1253–1265 · `lem:finiteiteration`

Finite iteration uses L times the potential increment strictly larger than the oscillation of the potential. All products of at most L scales, including the empty product, enter the bound.

**Scope.** The abstract iteration assumes a recursion, bounded operators and ordered kernel support modulo rapid error. Applying it still requires those hypotheses for the specific operators. The leading constant precedes the remainder order.

- [`Helmholtz.Nontrapping.uniform_kernel_iteration`](src/Helmholtz/UniformKernelIteration.lean#L93)

## 21. Lemma 5.1

Manuscript lines 1449–1458 · `lem:synthesis`

On the same measurement circle, the synthesis map costs k⁻¹ᐟ². The field difference has a two-sided comparison with the observation error, and the adjoint product has a Hilbert–Schmidt bound.

**Scope.** The shared family entry takes optical and forward-problem inputs. Track the same kernels in both comparisons and the factor given by the L² size of the contrast in the tails.

- [`Helmholtz.Simple.Upper.Incoming.Boundary.section_five_all_families`](src/FinishCrossGeometryFamily.lean#L131)
- [`Helmholtz.Optimality.AngularParity.Disk.Wide.lemma_5_1`](src/FinishB1Operators.lean#L118)
- [`Helmholtz.Simple.Upper.Incoming.Boundary.lemmas_5_1_to_7_of_sources`](src/FinishB1Section.lean#L102)

## 22. Lemma 5.2

Manuscript lines 1483–1497 · `lem:optics`

The point-source expansion uses a positive real leading amplitude with three derivatives and a real correction with one derivative. Boundary and interior remainders have respective L² orders k⁻¹ and k⁻³ᐟ².

**Scope.** Check that the optical inputs yield both remainder estimates and the uniform row bound on the same smooth approximation family and observation circle.

- [`Helmholtz.Simple.Upper.Incoming.Boundary.section_five_all_families`](src/FinishCrossGeometryFamily.lean#L131)
- [`Helmholtz.Simple.Upper.Uniform.lemma_5_2_actual`](src/FinishB1Optics.lean#L98)
- [`Helmholtz.Simple.Upper.Incoming.Boundary.common_circle_exists`](src/FinishB1Collar.lean#L58)
- [`Helmholtz.Paper.WKB.complex_along_twice`](src/CoWKBTransportNorm.lean#L27)
- [`Helmholtz.Paper.WKB.along_twice`](src/GeWKBCurve.lean#L27)

## 23. Lemma 5.3

Manuscript lines 1561–1568 · `lem:rigid`

The squared L² norm of the difference of the square roots of the coefficients, multiplied by 2π, is bounded by the squared tangential derivative norm of the travel-time discrepancy.

**Scope.** Check the Santaló change of variables, the boundary variation formula and the use of the physical distance for each metric.

- [`Helmholtz.Simple.Upper.Incoming.Boundary.section_five_all_families`](src/FinishCrossGeometryFamily.lean#L131)
- [`Helmholtz.Simple.Upper.Incoming.Boundary.lemma_5_3`](src/FinishB1Rigidity.lean#L40)
- [`Helmholtz.Simple.Upper.Incoming.Boundary.lemmas_5_1_to_7_of_sources`](src/FinishB1Section.lean#L102)

## 24. Lemma 5.4

Manuscript lines 1587–1599 · `lem:phaseband`

The preliminary phase bounds control the travel-time norm Y by D/k and D^(m+1), and the contrast norm by Y^(4/5). Clipping separates the L², gradient L¹ and H¹ bounds.

**Scope.** The class statement uses optical formulas, normal variation and smooth bounds. Check that the same measured discrepancy defines D throughout the decomposition.

- [`Helmholtz.Simple.Upper.Incoming.Boundary.section_five_all_families`](src/FinishCrossGeometryFamily.lean#L131)
- [`Helmholtz.Simple.Upper.Incoming.Boundary.lemma_5_4_class`](src/WFB3FinishClipping.lean#L15)
- [`Helmholtz.Simple.Upper.Incoming.Boundary.lemmas_5_1_to_4`](src/FinishB1Shared.lean#L134)
- [`Helmholtz.Main.Paper.plane_readings`](src/UnifiedObservations.lean#L35)

## 25. Lemma 5.5

Manuscript lines 1629–1635 · `lem:xray`

The negative half-order norm of the zero extension of a disk L² function is bounded by the L² norm of the geodesic ray transform in the stated boundary measure.

**Scope.** The disk entry uses LinearPeano, JacobiSignFormula, PolarJacobiFormula and SantaloIdentity. Verify almost-everywhere integration for complex representatives and uniformity across the original and approximating metrics.

- [`Helmholtz.Simple.Upper.Incoming.Boundary.section_five_all_families`](src/FinishCrossGeometryFamily.lean#L131)
- [`Helmholtz.Interfaces.RayForms.Disk.lemma_5_5_disk`](src/FinishCrossGeometryRay.lean#L239)
- [`Helmholtz.Interfaces.RayForms.lemma_5_5_at_collar`](src/FinishB2Xray.lean#L40)
- [`Helmholtz.Interfaces.RayForms.lemma_5_5_family`](src/FinishB2Xray.lean#L59)

## 26. Lemma 5.6

Manuscript lines 1751–1760 · `lem:finitephase`

On a single short arc, the squared oscillatory integral has the stationary leading term and two error terms for lambda ≥ 1. The real leading amplitude has three derivatives and the complex correction has one.

**Scope.** Check the uniform choice of arc, the arc length derivatives and both errors, including the inverse product of k and lambda. The stationary phase formula requires the stated finite derivative bounds.

- [`Helmholtz.Simple.Upper.Incoming.Boundary.section_five_all_families`](src/FinishCrossGeometryFamily.lean#L131)
- [`Helmholtz.Simple.Upper.Uniform.arc_and_disk`](src/FinishCrossSharpArcs.lean#L201)
- [`Helmholtz.Simple.Upper.Uniform.ShortArcs.derivatives`](src/FinishCrossSharpArcs.lean#L82)
- [`Helmholtz.Simple.Upper.Uniform.lemma_5_6`](src/FinishB3Stationary.lean#L44)
- [`Helmholtz.Simple.Upper.Uniform.short_and_stationary`](src/FinishB3Stationary.lean#L117)

## 27. Lemma 5.7

Manuscript lines 1852–1864 · `lem:stationary`

The Hilbert–Schmidt norm of the corrected adjoint product controls the negative half-order norm up to an L² error. Bounded inputs also satisfy a separate normal-operator test estimate.

**Scope.** Check the realization for real L² inputs and equality between the kernel integral and the squared norm defined using finite orthonormal systems. Keep the bounded-input hypothesis on the second estimate.

- [`Helmholtz.Simple.Upper.Incoming.Boundary.section_five_all_families`](src/FinishCrossGeometryFamily.lean#L131)
- [`Helmholtz.Simple.Upper.Uniform.lemma_5_7_hilbert_schmidt`](src/FinishCrossGeometryHS.lean#L220)
- [`Helmholtz.Simple.Upper.Uniform.arc_and_disk`](src/FinishCrossSharpArcs.lean#L201)
- [`Helmholtz.Simple.Upper.Uniform.lemma_5_7`](src/FinishB3Stationary.lean#L71)
- [`Helmholtz.Simple.Upper.Uniform.NormalTests.linf`](src/FinishB3Stationary.lean#L84)

## 28. Lemma 5.8

Manuscript lines 2037–2044 · `lem:tail`

The cases s = 2, 5/2 and m require whole-window error at most delta and L² separation of order Q^(−s), with unit Sobolev bounds and uniform nontrapping.

**Scope.** The angular-pair projection uses Paper, ClassicalFacts and AxisPlancherel. Check the C¹,¹ bounds and membership in the small simple class for s = m.

- [`Helmholtz.Main.Paper.angular_pair`](src/FinishCrossSharpOptimal.lean#L124)
- [`Helmholtz.Main.Paper.no_better_tail`](src/FinishCrossSharpTails.lean#L109)
- [`Helmholtz.Main.lemma_5_8_physical`](src/WFB3FinishSamples.lean#L28)
- [`Helmholtz.Main.Paper.sharp_tails`](src/WFB3FinishPrior.lean#L90)

## 29. Lemma 5.9

Manuscript lines 2084–2095 · `lem:concentratedtimes`

For each M, sufficiently small h gives two media with C² cost of order h^(m−2), lower bounds of orders h^m and h^(m+1/2), and travel-time discrepancy O(h^M) outside an exceptional set of area O(h²).

**Scope.** The indexed lemma_5_9_exact takes PathOmega and SmoothInitialValue. Check the actual violating set, its measurability and the threshold chosen after M. Distinguish any supplemental proof by its full namespace.

- [`Helmholtz.Main.lemma_5_9_exact`](src/FinishCrossSharpSamples.lean#L70)
- [`Helmholtz.Main.lemma_5_9_physical`](src/WFB3FinishSamples.lean#L64)
- [`Helmholtz.Concentration.P1S5Geometry.lemma_5_9_measurable`](src/WFB3ArcMeasure.lean#L38)

## 30. Lemma 6.1

Manuscript lines 2256–2262 · `lem:signs`

For positive multiplicities with odd total degree strictly below 2R, the sign sum over strictly increasing visit indices vanishes.

**Scope.** This finite identity concerns the ordered word. The scattering argument must separately identify its phases and multiplicities with this sum.

- [`Helmholtz2D.Signs.signs`](src/Helmholtz/Signs.lean#L254)

## 31. Lemma 6.2

Manuscript lines 2298–2304 · `lem:odd`

Odd derivatives of the scattering matrix at zero, for orders below 2R, decay faster than every prescribed inverse power of N on the closed window from N² to N^J for fixed integer J ≥ 3.

**Scope.** Track repeated visits and strict transitions through the same physical scattering matrix. Check the lens inputs and the passage to a basis-independent Hilbert–Schmidt norm.

- [`Helmholtz.Instability.P1HS.Cone.Manuscript.manuscript_lens_estimates`](src/FinishCrossSphere.lean#L23)
- [`Helmholtz.Instability.P1HS.Cone.Manuscript.odd_window`](src/FinishCrossSphereWindow.lean#L37)
- [`Helmholtz.Instability.P1HS.Cone.Manuscript.displacement_jet`](src/FinishCrossSphereHS.lean#L61)
- [`Helmholtz.Instability.P1HS.Cone.lens_estimates`](src/WFC2FinishLens.lean#L39)
- [`Helmholtz.Instability.P1HS.Cone.WFC1.odd_on_disk`](src/WFC1Odd.lean#L41)
- [`Helmholtz.Instability.P1HS.Cone.Manuscript.matrix_of_profile`](src/UnifiedLens.lean#L38)
- [`Helmholtz.Instability.P1HS.Cone.Manuscript.material_of_profile`](src/UnifiedLens.lean#L20)
- [`Helmholtz.Main.Angular.Reads.hs_error`](src/UnifiedScattering.lean#L64)

## 32. Lemma 6.3

Manuscript lines 2511–2517 · `lem:generator`

For every derivative order m, the generator is bounded by C_m k^(3/2) N^(L_m) throughout the closed parameter range of radius N⁻³ and for k ≥ max(1,k₋).

**Scope.** Check that C_m and L_m are independent of J and that both endpoints are covered. Verify the identification of the generator with the measured scattering family.

- [`Helmholtz.Instability.P1HS.Cone.Manuscript.manuscript_lens_estimates`](src/FinishCrossSphere.lean#L23)
- [`Helmholtz.Instability.P1HS.Cone.Manuscript.generator_range`](src/FinishCrossSphereWindow.lean#L129)
- [`Helmholtz.Instability.P1HS.Cone.Manuscript.GeneratorRange.physical_bound`](src/FinishCrossSphereWindow.lean#L165)
- [`Helmholtz.Instability.P1HS.Cone.Manuscript.generator_jet`](src/FinishCrossSphereHS.lean#L88)
- [`Helmholtz.Instability.P1HS.Cone.lens_estimates`](src/WFC2FinishLens.lean#L39)
- [`Helmholtz.Instability.P1HS.Cone.lens_generator`](src/CloseGenerator.lean#L114)
- [`Helmholtz.Instability.P1HS.Cone.Manuscript.matrix_of_profile`](src/UnifiedLens.lean#L38)
- [`Helmholtz.Main.Angular.Reads.hs_error`](src/UnifiedScattering.lean#L64)

## 33. Lemma B.1

Manuscript lines 2844–2857 · `lem:finitearea`

A nonzero real compactly supported C^r function in a thin strip has a line integral supported on a set of finite area. This integral is the imaginary part of a function with the specified Fourier cone and decay.

**Scope.** Check the full witness, including nontriviality, 0 < c < 1/32, r ≥ 6 and D ≥ max(20,r+8). Finite area alone would leave the support cone and derivative estimates open.

- [`Helmholtz.Concentration.Lines.lemma_B_1_nontrivial`](src/FinishCrossGeometryTravel.lean#L21)
- [`Helmholtz.Concentration.Lines.finite_area_goal`](src/FiniteAreaProof.lean#L32)

## 34. Lemma B.2

Manuscript lines 2953–2968 · `lem:realtravel`

The Taylor polynomial of real geodesic distance agrees with the formal critical value at the stationary angle. The remainder at parameter one is O(h^(J+1)) for points separated by a positive lower bound.

**Scope.** The indexed route takes PathOmega and SmoothInitialValue. Check the bilinear dot product, the stationary branch through the chord direction, minimizing paths inside the disk and the uniform separation threshold.

- [`Helmholtz.Concentration.BTwo.Ge.BVP.lemma_B_2_all_roots`](src/FinishCrossGeometryTravel.lean#L69)
- [`Helmholtz.Concentration.BTwo.Ge.BVP.lemma_B_2_value_at_one`](src/FinishCrossGeometryTravel.lean#L100)
- [`Helmholtz.Concentration.BTwo.Ge.BVP.lemma_B_2_all_degrees`](src/FinishCrossSharpTravel.lean#L85)
- [`Helmholtz.Concentration.BTwo.Ge.BVP.lemma_B_2_from_calculus`](src/FinishB2Travel.lean#L28)
- [`Helmholtz.Concentration.BTwo.Ge.BVP.smooth_contraction`](src/FinishB2Contraction.lean#L50)

## Additional declarations

- NativeTools — Helmholtz.Instability.P1HS.Cone.Source.compact_kernel_proved
- NativeTools — Helmholtz.Instability.P1HS.Cone.Source.Multiplier.plane_of_green
- NativeTools — Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.ProbeEnergy.tested
- NativeHigh — Helmholtz.Instability.P1HS.Cone.high_window_without_blocks
- NativeHigh — Helmholtz.Critical.WFC0.from_physical_rows
- NativeColumn — Helmholtz.HourD.HankelDecay.Horizontal.column_outgoing
- NativeColumn — Helmholtz.HourD.HankelDecay.Horizontal.column_same
- Native13 — Helmholtz.Instability.P1HS.Cone.high_from_rows
- B8Fresnel — Helmholtz.Simple.FiniteMorse.RealArc.GaussianB8.fresnel_limit
- B8General — Helmholtz.Simple.Upper.Incoming.Boundary.b8_measured_geometry
- B8General — Helmholtz.Simple.Diff.LowerAudit.theorem_1_2
- B8Unified — Helmholtz.Simple.Diff.LowerAudit.simple_stability
- PaperB8 — Helmholtz.Instability.P1HS.Cone.common_paper
- B8Interior — Helmholtz.Instability.P1HS.Cone.Source.LocalGraph.regular
- NativeCombined — Helmholtz.Simple.Upper.Incoming.Boundary.native_seven
- Physical51 — Helmholtz.Optimality.AngularParity.Disk.Wide.physical51
- NativePhysical — Helmholtz.Simple.Upper.Incoming.Boundary.physical_seven
- UnifiedFromCalculus — Helmholtz.Instability.P1HS.Cone.unified_from_calculus
- ObservationFromCalculus — Helmholtz.Nontrapping.ShellGain.Measured.observation_from_calculus
- SectionOneFromCalculus — Helmholtz.Instability.P1HS.Cone.section_one_from_calculus
- B8General — Helmholtz.Simple.Diff.LowerAudit.upper_for_fixed_class
- B8General — Helmholtz.Simple.Diff.LowerAudit.exponent_unique
- B8Interior — Helmholtz.Instability.P1HS.Cone.Source.LocalGraph.lifted_graph
- B8Interior — Helmholtz.Instability.P1HS.Cone.Source.LocalGraph.derivative_back
- ClockFromNative — Helmholtz.Simple.Upper.Incoming.Boundary.expansion54_from_bound
- ClockHigh — Helmholtz.Simple.Upper.Incoming.Boundary.expansion54_of_optics
- NativeClip — Helmholtz.Simple.Upper.Incoming.Boundary.clip_of_expansion
- NativeColumn — Helmholtz.HourD.HankelDecay.Horizontal.action_bound
- NativeColumn — Helmholtz.HourD.HankelDecay.Horizontal.action_regular
- NativeColumn — Helmholtz.HourD.HankelDecay.Horizontal.series_real
- NativeCombined — Helmholtz.Simple.Upper.Incoming.Boundary.native52_and_clock
- NativeCombined — Helmholtz.Simple.Upper.Incoming.Boundary.native_five_one_to_four
- NativeHigh — Helmholtz.Critical.WFC0.compact_before_detection
- NativeHigh — Helmholtz.Critical.WFC0.upper_window_failure
- NativePhysical — Helmholtz.Simple.Upper.Incoming.Boundary.clipping_at_collar
- NativePhysical — Helmholtz.Simple.Upper.Incoming.Boundary.clipping_from_physics
- NativeTools — Helmholtz.Instability.P1HS.Cone.Source.row_inner
- NativeTools — Helmholtz.Instability.P1HS.Cone.Source.kernel_action
- NativeTools — Helmholtz.Instability.P1HS.compact_columns
- NativeTools — Helmholtz.Instability.P1HS.Cone.Source.Multiplier.radial_identity
- NativeTools — Helmholtz.Instability.P1HS.Cone.Source.Multiplier.density_point
- NativeTools — Helmholtz.Instability.P1HS.Cone.Source.Multiplier.force_mem
- NativeTools — Helmholtz.Instability.P1HS.Cone.Source.Multiplier.scale_solution
- NativeTools — Helmholtz.Instability.P1HS.Cone.Source.Multiplier.compact_radius
- NativeTools — Helmholtz.Instability.P1HS.Cone.Source.Multiplier.localized
- NativeTools — Helmholtz.Instability.P1HS.Cone.Source.Multiplier.bracket_jet
- NativeTools — Helmholtz.Instability.P1HS.Cone.Source.Multiplier.integrated
- NativeTools — Helmholtz.Instability.P1HS.Cone.Source.Multiplier.mixed_zero
- NativeTools — Helmholtz.Instability.P1HS.Cone.Source.Multiplier.gps_at_radius
- NativeTools — Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.ProbeEnergy.cross_mass
- Physical51 — Helmholtz.HourD.geometry_simple51
- FromCalculus — Helmholtz.Main.stability_from_calculus
- PhysicalLocal — Helmholtz.Main.Evaluation.physical_propagation
- PhysicalLocal — Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree.physical_rules
- FamilyAcceptance — Helmholtz.Main.stability_from_euclidean
- FamilyAcceptance — Helmholtz.Main.SectionThree.closure_from_family
- StabilityAndBlock — Helmholtz.Main.stability_and_block
- LowerPhysics — Helmholtz.Simple.Diff.LowerAudit.lower_physics
- UnifiedFromProfile — Helmholtz.Instability.P1HS.Cone.unified_from_profile
