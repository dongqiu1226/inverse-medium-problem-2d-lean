# Audit scope

The candidate contains 3708 modules. This record combines a preserved baseline with incremental checks. There is no claim of a full clean rebuild or a GitHub-hosted verification.

| Group | Kernel replay |
|---|---|
| Archived 3,593 modules | 54,644 distinct declarations, 146 shared theorem copies, 114 compiler-generated unsafe recursors excluded |
| Next 20 modules and SharedDensity | 277 declarations including two shared equation proofs |
| Eight B9 modules | 68 declarations |
| MovingOrbit, RoughSeparation, PhysicalRays, JointFamily, MovingBandsB10, GreenB10, SamplesB10, IndependentB10, ContrastB10, FiveB10, SameReadings, PublicWindows, CriticalPublic, JointB10 | 93 declarations |

The 21-module replay encountered `Helmholtz.P1S4Actual.restricted.eq_1` and `Helmholtz.Nontrapping.ShellGain.Arc.pathAt.eq_1` in the imported environment. Both were theorems. Their types, universe parameters and mutual groups matched the imported declarations. The replay checked both submitted proof terms again under fresh names. Counts from separate passes include shared declarations and must not be added to infer a distinct global count.

The B9 sources match the incoming manifest. Six rebuilt objects are byte-identical to the submitted versions. For AlignedB9 and JointB9, the two serialized objects that differed, all 13 declaration types, universe parameter lists and bodies matched. The B10 objects were imported from the handoff, checked against the source manifest and replayed against the integrated dependencies.

## Paper index and dependency audit

The manuscript used for the index has SHA-256 `cfca6635c71180da9032d6783c077a5b411012cd857acad618585ecfa70d88bc`. Each of the 34 labels occurs at the recorded opening line and has an environment ending at the recorded last line. The source locations of all 159 distinct indexed names were checked against their owning modules and the corresponding declaration lines. The archived types cover 346 names in total.

[Trace.lean](Trace.lean) checks 376 theorem entries in the first increment and follows constants referenced in declaration bodies. The 73 roots are the statements named in the column headers of ProofPaths.tsv. The traversal omits declarations reached solely through a declaration's type. It does include types that are subexpressions of a body. This is a syntactic dependency test. It cannot decide whether a hypothesis can be removed mathematically. The B9 trace requires 19 specific dependencies. The physical and B9 combined proofs both reach `Surface.chart_rules`. The independent stability proof does not.

The baseline and incremental inspections reject local axiom declarations and check theorem dependencies against the allowlist `propext`, `Classical.choice` and `Quot.sound`. Named hypotheses, including assumptions inside structures, can survive these checks. For full_rates_21, [CurrentScope.md](CurrentScope.md) and [Parameters21.md](Parameters21.md) identify the remaining mathematical inputs. Earlier entry points have separate historical checks.

[Integration.tsv](Integration.tsv) records source and object hashes for additions to the original 3,544 modules. Object hashes are specific to the audited environment and may differ across platforms. The public [reproduction instructions](BUILD.md) run the complete replay in a fresh project environment, where no project declaration should be pre-imported.


## Joint incremental audit

SphereInverse, ChartLocal21, ObservedBand21, Map21, SpectralRule21, SphereClock21, Integrated21, HarmonicTail21, ChartModel21 contributed 100 declarations to a separate kernel replay. The incremental axiom audit covered 79 theorem entries and 13 selected types. The new proof paths start at Helmholtz.Main.measured_families, Helmholtz.Instability.P1HS.Cone.integrated_results_21.

The measured and integrated entries were traversed in the joint environment before this incremental check. The eight-root project graph separates references in types from references in bodies. The index columns were extracted from the body edges of that graph, with an explicit test for missing nodes. No signature-only edge was treated as a proof-body dependency. The public checker can reproduce the columns directly from the compiled modules.

The measured family result reaches the common density construction and the intrinsic Graf lemma. The rate proof uses the comparison estimate and the block argument. The decay proof, including transfer of separation to the smoothed trajectories, is a second branch of the same experiment. The integrated statement combines these results with a single forward operator constructed in Section 5. For the alternate paths in [the index review](IndexReview.md), all 40 distinct edges were checked against their declaration bodies.

The integrated proof accepts a common spherical operator class under its explicit chart hypothesis. The reductions for the elliptic inverse and right cutoff narrow the conditions on that class. A separate construction of the class must be checked at its own entry point.

The additional edge check examined 265 distinct references, including the 40 historical edges and the positive [entry paths](BodyRoutes.tsv). The [rate paths](RatesPaths.tsv) distinguish the two short-time actions and list the targets absent from the rate proof.


## DeltaB incremental audit

ChartOutput21, WaveMetric21, CommonScale21, ChartBounds21, RawModuli, PeakSix, CompactInterior contributed 90 declarations to a separate kernel replay. The incremental axiom audit covered 74 theorem entries and 11 selected types. The new proof paths start at Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass.output_cut, Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.physical_arc, Helmholtz.Main.JointFamily.common_scale, Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass.smoothing_from_graphs, Helmholtz.Simple.Diff.LowerAudit.Coefficients.physical_moduli, Helmholtz.Main.Unified.peak_six, Helmholtz.Instability.P1HS.Cone.PhysicalPropagation.CompactTheory.interior.

In [ChartBounds21](src/ChartBounds21.lean), the energy window follows from admissibility and smoothness on the stated parameter range. The smoothing implication retains operator negligibility and weighted matrix-element bounds for all angular degrees and all decay orders. It does not construct those bounds. [WaveMetric21](src/WaveMetric21.lean) identifies the Hamilton equation for a given unit trace in a round chart. [ChartOutput21](src/ChartOutput21.lean) requires the disk wavefront hypothesis and a positive scale decreasing strictly to zero. [CommonScale21](src/CommonScale21.lean) works in a given experiment with the left quantizer.

The handoff checks covered six manifest items for RawModuli, five for PeakSix and three for CompactInterior. [The modulus theorem](src/RawModuli.lean) starts from PhysicalSharp. [The peak equivalence](src/PeakSix.lean) assumes a pair, a positive compact frequency set and a specified point in that set. [The local cutoff argument](src/CompactInterior.lean) transfers the compactly supported elliptic and transport statements to the interior theory. These compactly supported statements remain inputs. The seven additional entry columns record separate proofs. Their appearance in the archive does not change the dependence of integrated_results_21.


## DeltaC incremental audit

SphereDegree21, CutTail21, DiskPacket21, ChartRules21, GraphWeights21, FiniteCore21, Concrete21, JointConcrete21 contributed 48 declarations to a separate kernel replay. The incremental axiom audit covered 38 theorem entries and 8 selected types. The new proof paths start at Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.degree_decay_of_smoothing, Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass.gap_of_products, Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass.packet_transfer, Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.concrete_rules, Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass.residual_to_smoothing, Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass.finite_core, Helmholtz.Instability.P1HS.Cone.concrete_results_21, Helmholtz.Instability.P1HS.Cone.joint_concrete_21.

The construction in [concrete_results_21](src/Concrete21.lean) fixes one disk operator and one harmonic basis. It chooses the chart transfer, obtains conformality, and checks positivity on the physical phase region. The symbol calculus in [concrete_rules](src/ChartRules21.lean) uses this same transfer, basis and scale. The Euclidean packet test and the disk wavefront hypothesis remain inputs. The parametric multiplier, local remainder and Hamilton transport statements must hold at the chosen chart and scale.

[JointConcrete21](src/JointConcrete21.lean) specializes the modulus and peak statements to the forward operator returned by concrete_results_21. Its local PDE argument uses CompactTheory.interior. That argument requires the elliptic and transport theorems under the compact support conditions. A proof of the rate estimate alone does not supply the full list of hypotheses of this combined entry.

The separate [weighted implication](src/GraphWeights21.lean) uses residual bounds at order d + 2l for weights of order l. [FiniteCore21](src/FiniteCore21.lean) takes a finite subcover of the compact support, assuming the specified local germ condition. The proof paths distinguish these supporting statements from the inputs used in the two combined proofs.

The body graph reaches 36,914 local declarations from concrete_results_21 and 36,971 from joint_concrete_21. Each graph reaches 83 of the original indexed names across 28 rows. For each of the other six rows there is a path to the comparison declaration in the historical proof-edge table. The new combined entry reaches physical_moduli, Unified.peak_six, CompactTheory.interior and concrete_results_21 directly. Its rate component reaches JointFamily.common_scale. The supporting multiplier_window, smoothing_from_graphs, residual_to_smoothing and finite_core remain separate from this combined proof.


## DeltaD incremental audit

SpectralTail21, EnergyCut21, CompactAction21, FlowTube21, ChartReduction21, Coherent21, FlatTests21, PlaneInterior, LimitRays21, CompactResults21 contributed 171 declarations to a separate kernel replay. The incremental axiom audit covered 133 theorem entries and 22 selected types. The new proof paths start at Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass.residual_right, Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass.energy_neighborhood, Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass.all_multipliers, Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass.compact_trace, Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass.compact_transport, Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass.packets, Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass.disk_front, Helmholtz.Instability.P1HS.Cone.PhysicalPropagation.PlaneTheory.interior, Helmholtz.Main.JointFamily.limit_rays, Helmholtz.Instability.P1HS.Cone.compact_results_21.

The compact formulation reaches 37,111 local declarations in the body graph. It has 83 indexed names in 28 rows. The six remaining rows have comparison witnesses. Fourteen [direct references](CompactEdges.tsv) were checked on the imported proof terms. The [path table](CompactRoutes.tsv) also records longer routes for the new entries.

The direct references from compact_results_21 include the packet estimate, disk wavefront, multiplier construction, local error, transport, PlaneTheory.compact and joint_concrete_21. The local composition argument uses finite_core. The transport argument uses compact_trace. The multiplier, local error and transport arguments each invoke residual_to_smoothing, which uses smoothing_from_graphs. This statement calls the compact form of PlaneTheory. The separate PlaneTheory.interior column concerns the implication for general interior points.

The combined theorem retains coherent evaluation, sampling, exterior and smooth-dependence conditions. The compact multiplier, spectral separation, finite local composition and compact Egorov assumptions must still hold for the specified chart and scales. The theorem does not establish these assumptions from the physical parameters alone.


## DeltaE incremental audit

JointPlane21, OpenGronwall21 contributed 5 declarations to a separate kernel replay. The incremental axiom audit covered 4 theorem entries and 2 selected types. The new proof paths start at Helmholtz.Instability.P1HS.Cone.joint_plane_21, Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass.before_exit.

The [section audit](Section24Audit.md) concerns joint_concrete_21 and six other starting points. Its 574 shortest paths were checked against the assembled local graph. Those paths use 288 distinct references. The incremental check tests the 237 direct references outside the two preceding edge tests, bringing the total of distinct tested references to 516.

The later entry joint_plane_21 uses the compact consequence of the whole-plane theory. It retains the assumptions on coherent evaluation, sampling and the exterior estimate. It also applies the common-subsequence convergence result. The first exit bound in before_exit uses the differential inequality only inside the prescribed ball.


## DeltaF incremental audit

RayField21, FlowDependence21, Standalone21, SpectralGap21, CutFromAction, UnmaskUnit, FullRates21 contributed 32 declarations to a separate kernel replay. The incremental axiom audit covered 26 theorem entries and 7 selected types. The new proof paths start at Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass.solve_ray, Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass.smooth_dependence, Helmholtz.Main.theorem_1_1_direct, Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass.cutoff_from_composition, Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass.residual_cut, Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass.unmask_unit, Helmholtz.Instability.P1HS.Cone.full_rates_21.

The 26 [direct reference checks](FullRatesEdges.tsv) include smooth_dependence to before_exit and solve_ray. The main proof uses residual_cut and unmask_unit. The independent argument cutoff_from_composition uses residual_sub and exact_symbol. It does not occur in the combined proof. Both routes address the same order of cutoff error.

The FullRates21 manifest covers the module itself and its six direct imports. Their hashes and the displayed source declaration match the local handoff. The combined statement reaches 37,144 local declarations and 83 names across 28 index rows. Each remaining row has a path to a comparison result. The standalone statement reaches 15,242 local declarations and 43 indexed names across 14 rows. It also reaches the comparison results for rows 7, 15 and 20. The two counts refer to separate starting points in the [path table](FullRatesPaths.tsv).


## DeltaG incremental audit

MultiplierIdeal21, PackedNorm21, TestProducts21, TestCriterion21, BasisChoice21, InvariantChart21, PhysicalWindows, PaperNorms, DirectFive, UniformSharp, ExactData, SampledRates21, ObservedRates21 contributed 81 declarations to a separate kernel replay. The incremental axiom audit covered 59 theorem entries and 15 selected types. The new proof paths start at Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass.product_rep, Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass.packed_test, Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass.action_from_tests, Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass.test_criterion, Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.same_harmonic_chart, Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass.invariant_calculus, Helmholtz.Main.WindowAudit.background_valid, Helmholtz.Main.WindowAudit.read, Helmholtz.Instability.P1HS.Cone.theorem_1_2_coefficient_rates, Helmholtz.Main.WindowAudit.common_threshold, Helmholtz.Main.WindowAudit.all_data, Helmholtz.Main.both_samples, Helmholtz.Instability.P1HS.Cone.observed_rates_21.

The input block of observed_rates_21 agrees with full_rates_21 after whitespace normalization. The same F, K and Q are used throughout. The subset estimate in the sharpness statement requires exp(-D K) at most the error level. Harmonic frame invariance and the disk test criterion have separate proofs under their own hypotheses. A check of the combined entry alone does not verify their hypotheses. The earlier checklists record older entry points.


## DeltaH incremental audit

DegreeBlock21, GraphSeries21, GraphCriterion21, WaveIdeal21, WaveTests21 contributed 42 declarations to a separate kernel replay. The incremental axiom audit covered 37 theorem entries and 5 selected types. The new proof paths start at Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass.block_bound, Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass.weighted_estimate, Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass.graph_criterion, Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass.wave_preserves, Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass.egorov_criterion.

The first equivalence requires a resolution and frequencies bounded below by one. The reverse residual estimate uses the two-sided spectral block bound and an absolutely summable weight. The second equivalence uses a harmonic basis, the zero estimate and scales tending to zero. These tests supplement the observed result. They do not change its statement.


## DeltaI incremental audit

ResidualIdeal21, CompositionTests21, SymbolRates21, BlockMoment21, PolynomialBlocks21 contributed 47 declarations to a separate kernel replay. The incremental axiom audit covered 40 theorem entries and 5 selected types. The new proof paths start at Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass.ideal_of_ordinary, Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass.composition_criterion, Helmholtz.Instability.P1HS.Cone.symbol_rates_21, Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass.moment_product, Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass.ideal_of_growth.

The test formulation changes three hypotheses by equivalences. Ordinary composition requires both the finite test composition and stability under residual multiplication. The converse is part of [CompositionTests21](src/CompositionTests21.lean). The implication from polynomial block growth is independent of the joint statement. The exact output block matches observed_rates_21. The symbol calculus and transport theorem remain conditional.


## DeltaJ incremental audit

LocalPartition21, SingleMask21, MaskAssembly21, KernelPowers21, HalfLine21, LocalRates21 contributed 39 declarations to a separate kernel replay. The incremental axiom audit covered 30 theorem entries and 6 selected types. The new proof paths start at Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass.test_induction, Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass.mask_of_ordinary, Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass.mask_criterion, Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass.ideal_of_powers, Helmholtz.Main.both_limits, Helmholtz.Instability.P1HS.Cone.local_rates_21.

The local formulation uses a single compact real cutoff in both product orders and a separate residual ideal property. [MaskAssembly21](src/MaskAssembly21.lean) relates this formulation to ordinary composition. [KernelPowers21](src/KernelPowers21.lean) supplies an independent sufficient condition for the ideal property. The cutoff criterion does not assert existence of the required calculus. LocalRates21 uses the same physical map and preserves both rates. Continuity extends the bound from a dense set. A fixed finite sample set does not satisfy this condition.

The fully printed types of local_rates_21 and symbol_rates_21 agree character for character after changing the declaration name, replacing MaskProducts by TestComposition and removing the new BothLimits conjunction. The value of local_rates_21 directly references symbol_rates_21, composition_criterion, mask_criterion and both_limits. The new conclusion retains the exponents 4/5 and 3/4 and uses constants chosen before the samples and the physical representatives.
