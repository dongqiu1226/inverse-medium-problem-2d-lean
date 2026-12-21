import UnifiedPaper
import FinishCrossEarlyBand
import FinishCrossStaticComplex
import FinishCrossObservation
import FinishCrossGeometryFamily
import FinishCrossGeometryTravel
import FinishCrossSharpTravel
import WFB3FinishClipping
import HourBComparison
import HourCriticalCharts
import HourDAdjoint
import ResearchEntries
import PaperLoss
import PaperWindows

/-! main.tex 139–347. Import UnifiedPaper alone for the public theorem.
This audit target also covers stand-alone lemmas and the historic checks.
The source roots are stage5 and stage5/pending. -/
#check Helmholtz.Instability.P1HS.Cone.unified_results
#check Helmholtz.Main.Unified
#check Helmholtz.Main.Unified.window
#print axioms Helmholtz.Main.Unified.window
#check Helmholtz.Main.Angular.scatteringMatrix
#check Helmholtz.Main.Angular.Reads.hs_error
#check Helmholtz.Main.Angular.Reads.independent
#check Helmholtz.Main.Paper.compare_readings
#check Helmholtz.Main.Paper.compact_window
#check Helmholtz.Main.Paper.plane_readings
#check Helmholtz.Main.pair_readings
#check Helmholtz.Instability.P1HS.Cone.Manuscript.matrix_of_profile
#check Helmholtz.Instability.P1HS.Cone.Manuscript.material_of_profile
#check Helmholtz.Paper.WKB.along_twice
#check Helmholtz.Paper.WKB.complex_along_twice
#print axioms Helmholtz.Instability.P1HS.Cone.unified_results
#print axioms Helmholtz.Main.Angular.Reads.hs_error
#print axioms Helmholtz.Main.Angular.Reads.independent
#print axioms Helmholtz.Main.Paper.compare_readings
#print axioms Helmholtz.Main.Paper.compact_window
#print axioms Helmholtz.Main.Paper.plane_readings
#print axioms Helmholtz.Main.pair_readings
#print axioms Helmholtz.Instability.P1HS.Cone.Manuscript.matrix_of_profile
#print axioms Helmholtz.Instability.P1HS.Cone.Manuscript.material_of_profile
#print axioms Helmholtz.Paper.WKB.along_twice
#print axioms Helmholtz.Paper.WKB.complex_along_twice

-- Intermediate statements and previous entry points.
#check Helmholtz.Continuation.Original.Sobolev.delivery_c11
#check Helmholtz.Continuation.Original.Sobolev.delivery_h52
#check Helmholtz.Continuation.Original.Sobolev.delivery_limits
#check Helmholtz.Simple.sharp_from_fixed_regularity
#check Helmholtz.Instability.P1HS.Cone.critical_and_fixed

#check Helmholtz.WFA1.paper_commutator
#check Helmholtz.Concentration.P1S5Geometry.concentration_of_regular_evaluation
#check Helmholtz.Instability.Sphere.localized_half
#check Helmholtz.Instability.WeylLoss.remainder_bound
#check Helmholtz.Main.full_data
#check Helmholtz.Instability.coverage_and_detection

#check Helmholtz.Continuation.Original.Sobolev.stability_of_resolvent
#check Helmholtz.Simple.sharp_from_responses
#check Helmholtz.Instability.P1HS.Cone.instability_from_charts
#check Helmholtz.Concentration.P1S5Geometry.concentration_from_analysis
#check Helmholtz.Interfaces.RayForms.uniform_ray_of_polar_data
#check Helmholtz.Nontrapping.ShellGain.radial_from_fields
#check Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.physical_rejection
#check Helmholtz.Simple.simple_rates
#check Helmholtz.Instability.P1HS.Cone.WFC1.uniform_near
#check Helmholtz.Nontrapping.ShellGain.signal_from_prior
#check Helmholtz.Nontrapping.ShellGain.radial_from_prior
#check Helmholtz.Instability.P1HS.Cone.WFC1.control_from_strips
#check Helmholtz.Instability.P1HS.Cone.instability_from_strips
#check Helmholtz.Instability.P1HS.Cone.instability_from_modes
#check Helmholtz.P1S5Flow.Perturb.localized_field

-- Source-level candidates, pending elaboration and completion of the named internal inputs.
#check Helmholtz.Nontrapping.ShellGain.stability_c11
#check Helmholtz.Nontrapping.ShellGain.stability_h52
#check Helmholtz.Simple.Diff.simple_upper
#check Helmholtz.Simple.Diff.small_rates
#check Helmholtz.Simple.physical_tail_small
#check Helmholtz.Instability.P1HS.Cone.critical_from_rows
#check Helmholtz.Instability.P1HS.Cone.Source.law
#check Helmholtz.Simple.Diff.fixed_upper
#check Helmholtz.Simple.Diff.fixed_rates
#check Helmholtz.Instability.P1HS.Cone.Source.fundamental
#check Helmholtz.Instability.P1HS.Cone.critical_family
#check Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.physical_diagonal
#check Helmholtz.Simple.Diff.optical_upper
#check Helmholtz.Simple.Diff.optical_rates
#check Helmholtz.Instability.P1HS.Cone.critical_physical
#check Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap.actual_window
#check Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap.trace_identity
#check Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap.physical_window
#check Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap.complement_gain
#check Helmholtz.Nontrapping.ShellGain.Causal.actual_gram
#check Helmholtz.Nontrapping.ShellGain.Causal.physical_disk_density
#check Helmholtz.Simple.Diff.Launched.measured_upper
#check Helmholtz.Simple.Diff.Launched.measured_rates
#check Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap.shared_clock
#check Helmholtz.Nontrapping.ShellGain.Causal.paired_windows
#check Helmholtz.Nontrapping.ShellGain.Elliptic.raw_c11
#check Helmholtz.Nontrapping.ShellGain.Elliptic.raw_h52
#check Helmholtz.Instability.P1HS.Cone.critical_raw
#check Helmholtz.Instability.P1HS.Cone.critical_charts
#check Helmholtz.Nontrapping.ShellGain.Elliptic.charts_c11
#check Helmholtz.Nontrapping.ShellGain.Elliptic.charts_h52
#check Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap.smooth_mass
#check Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap.physical_band
#check Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.round_theory
#check Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.half_read
#check Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.masked_of_uncut
#check Helmholtz.Nontrapping.ShellGain.Arc.Plan.moving
#check Helmholtz.Nontrapping.ShellGain.Arc.seed_kernel
#check Helmholtz.Nontrapping.ShellGain.Arc.experiment_sobolev
#check Helmholtz.Nontrapping.ShellGain.Arc.experiment_c11
#check Helmholtz.Instability.P1HS.Cone.critical_raw_exists
#check Helmholtz.Instability.P1HS.Cone.critical_measured
#check Helmholtz.Main.theorem_1_1
#check Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.ChartRules.calculus
#check Helmholtz.Simple.Upper.Incoming.WaveGeometry.measured
#check Helmholtz.Simple.Upper.Incoming.simple_upper
#check Helmholtz.Simple.Upper.Incoming.simple_sharp
#check Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.disk_gradient
#check Helmholtz.Nontrapping.ShellGain.Elliptic.poisson_gradient
#check Helmholtz.Simple.Upper.HalfOrder.Variation.of_geodesics
#check Helmholtz.Simple.Upper.Incoming.Boundary.RawGeometry.disk
#check Helmholtz.Simple.Upper.Incoming.Boundary.JetBounds.optical
#check Helmholtz.Simple.Diff.UpperRates.of_approximation
#check Helmholtz.Simple.Upper.Incoming.simple_upper_limit
#check Helmholtz.Simple.Upper.Incoming.Boundary.JetBounds.raw

-- This iteration. Only names are recorded until a separate build.
#check Helmholtz.Main.theorem_1_1_physical
#check Helmholtz.Simple.Diff.Regularization.data_limit
#check Helmholtz.Simple.Diff.Regularization.small_rates
#check Helmholtz.Critical.WFC0.select_detector
#check Helmholtz.Instability.P1HS.Cone.theorem_1_3
#check Helmholtz.Instability.P1HS.Cone.corollary_1_1
#check Helmholtz.Instability.P1HS.Cone.critical_all_classes
#check Helmholtz.Simple.Upper.Incoming.Boundary.measured_geometry
#check Helmholtz.Main.theorem_1_2
#check Helmholtz.Main.simple_part
#check Helmholtz.Simple.Diff.Regularization.one_map
#check Helmholtz.Simple.Diff.UpperRates.unique_mean
#check Helmholtz.Simple.Diff.SharpRates.power
#check Helmholtz.Simple.Diff.SharpRates.superexponential
#check Helmholtz.Simple.Diff.small_square
#check Helmholtz.Main.Paper
#check Helmholtz.Instability.P1HS.Cone.paper_results
#check Helmholtz.Main.lemma_5_8_physical
#check Helmholtz.Main.lemma_5_9_physical
#check Helmholtz.Instability.P1HS.Cone.lens_estimates
#check Helmholtz.Concentration.BTwo.Ge.BVP.lemma_B_2
#check Helmholtz.Interfaces.RayForms.lemma_5_5_family
#check Helmholtz.Simple.Upper.Uniform.short_and_stationary
#check Helmholtz.Simple.Upper.Incoming.Boundary.lemma_5_4_class
#check Helmholtz.Main.Paper.sharp_tails
#check Helmholtz.Main.Paper.instability
#check Helmholtz.Main.Paper.fixed_background

#check Helmholtz.Instability.P1HS.Cone.section_one_results
#check Helmholtz.Main.SectionOne

-- main.tex: independent results in manuscript order
#check Helmholtz.Main.Paper.physical_nontrapping
#check Helmholtz.Main.family_c11
#check Helmholtz.Main.prior_c11
#check Helmholtz.Main.prior_h52
#check Helmholtz.Main.physical_errors
#check Helmholtz.Main.PaperRates.fixed
#check Helmholtz.Main.PaperRates.moving
#check Helmholtz.Main.Paper.uniform_nontrapping
#check Helmholtz.Main.Paper.independent_costs
#check Helmholtz.Main.Paper.sharp_observations
#check Helmholtz.Main.Paper.optimal_pairs
#check Helmholtz.Main.Paper.precise_band
#check Helmholtz.Main.Paper.optimality
#check Helmholtz.Main.Paper.all_scales
#check Helmholtz.Main.OpticalAudit.geometry
#check Helmholtz.Main.OpticalAudit.compact_escape
#check Helmholtz.Main.OpticalAudit.jacobi
#check Helmholtz.Main.OpticalAudit.regular
#check Helmholtz.Main.Paper.obstruction
#check Helmholtz.Main.WindowObstruction.dyadic
#check Helmholtz.Main.Paper.section_one
#check Helmholtz.Main.OpticalAudit.focal
#check Helmholtz.Main.OpticalAudit.uniform_jets
#check Helmholtz.Main.OpticalAudit.jet_bound
#check Helmholtz.Main.SectionTwo.lemma_2_1_family
#check Helmholtz.Main.SectionTwo.closure_no_reverse
#check Helmholtz.Main.SectionTwo.uniform_escape
#check Helmholtz.Main.SectionTwo.optical_separation
#check Helmholtz.Main.SectionTwo.flow
#check Helmholtz.Concentration.Shortening.Rounding.Coarse.lemma_2_1
#check Helmholtz.Main.SectionTwo.lemma_2_2_family
#check Helmholtz.Main.SectionTwo.observed_cut
#check Helmholtz.Main.SectionTwo.cuts
#check Helmholtz.Main.SectionTwo.bounded
#check Helmholtz.WaveWindow.Control.lemma_2_2
#check Helmholtz.Main.SectionTwo.lemma_2_3_measured
#check Helmholtz.Main.SectionTwo.comparison
#check Helmholtz.Direct.Comparison.lemma_2_3
#check Helmholtz.Main.SectionThree.closure_to_data
#check Helmholtz.Main.SectionThree.estimates
#check Helmholtz.WFA2.entire_from_tests
#check Helmholtz.Direct.Comparison.graph_lift
#check Helmholtz.Main.SectionThree.physical
#check Helmholtz.Main.SectionThree.operator_approximation
#check Helmholtz.Direct.Comparison.lemma_3_2_intrinsic
#check Helmholtz.Main.SectionThree.observed
#check Helmholtz.Main.SectionThree.measured
#check Helmholtz.Direct.Comparison.proposition_3_3
#check Helmholtz.Direct.Comparison.corollary_3_1
#check Helmholtz.Main.Paper.physical_blocks
#check Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.Rules.reduce
#check Helmholtz.Main.PaperRates.proposition_4_1
#check Helmholtz.Nontrapping.ShellGain.Annulus.general
#check Helmholtz.Main.Evaluation.ComplexProfile.lemma_4_2_complex
#check Helmholtz.Main.Evaluation.lemma_4_2_general
#check Helmholtz.Main.Evaluation.lemma_4_2
#check Helmholtz.P1S4Global.rapid
#check Helmholtz.P1S4Resolvent.uncut
#check Helmholtz.Nontrapping.ShellGain.Arc.Experiment.lemma_4_3
#check Helmholtz.Nontrapping.ShellGain.Arc.lemmas_4_3_and_4_8
#check Helmholtz.Nontrapping.ShellGain.Arc.Experiment.lemma_4_3_kernel
#check Helmholtz.Main.Evaluation.all_real_orders
#check Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap.field_tail
#check Helmholtz.Nontrapping.ShellGain.Early.lemma_4_4
#check Helmholtz.Nontrapping.ShellGain.Early.CutoffExtension.lemma_4_4_complex
#check Helmholtz.Nontrapping.ShellGain.Early.CutoffExtension.real_case
#check Helmholtz.P1S4Moving.Calculus.short
#check Helmholtz.P1S4Actual.short_one
#check Helmholtz.Nontrapping.ShellGain.Arc.FullDiskRows.normalized
#check Helmholtz.Nontrapping.ShellGain.Measured.common_observation
#check Helmholtz.Nontrapping.ShellGain.Arc.lemma_4_5
#check Helmholtz.Nontrapping.ShellGain.Arc.Experiment.full_disk
#check Helmholtz.Nontrapping.ShellGain.Measured.ComplexGram.Unweighted.literal
#check Helmholtz.Nontrapping.ShellGain.Measured.ComplexGram.lemma_4_6_band
#check Helmholtz.Nontrapping.ShellGain.Measured.ComplexGram.lemma_4_6_paper
#check Helmholtz.Nontrapping.ShellGain.Measured.lemma_4_6_physical
#check Helmholtz.Nontrapping.ShellGain.Measured.MeasuredFamily.joint
#check Helmholtz.Nontrapping.ShellGain.Measured.ComplexGram.lemma_4_6_complex
#check Helmholtz.Nontrapping.ShellGain.Arc.Experiment.lemma_4_6
#check Helmholtz.Nontrapping.ShellGain.Late.gram_of_diagonal
#check Helmholtz.Nontrapping.ShellGain.Measured.lemma_4_7
#check Helmholtz.Nontrapping.ShellGain.Measured.lemmas_4_6_to_8
#check Helmholtz.Nontrapping.ShellGain.Measured.lemma_4_7_paper
#check Helmholtz.Nontrapping.ShellGain.Measured.PaperFamily.for_profile
#check Helmholtz.Nontrapping.ShellGain.Measured.PaperAt.samples
#check Helmholtz.Nontrapping.ShellGain.Measured.lemma_4_7_complex
#check Helmholtz.Nontrapping.ShellGain.Measured.lemma_4_7_experiment
#check Helmholtz.Nontrapping.ShellGain.Measured.mixed
#check Helmholtz.Nontrapping.ShellGain.Arc.lemma_4_8
#check Helmholtz.Nontrapping.ShellGain.Arc.lemma_4_8_paper
#check Helmholtz.Nontrapping.ShellGain.Arc.pinned_plan
#check Helmholtz.Nontrapping.ShellGain.Late.LongJets.literal
#check Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap.shared_plateau
#check Helmholtz.Nontrapping.ShellGain.Late.Stage.rapid_annulus
#check Helmholtz.Nontrapping.ShellGain.Late.exact_product_path
#check Helmholtz.Nontrapping.uniform_kernel_iteration
#check Helmholtz.Simple.Upper.Incoming.Boundary.section_five_all_families
#check Helmholtz.Optimality.AngularParity.Disk.Wide.lemma_5_1
#check Helmholtz.Simple.Upper.Incoming.Boundary.lemmas_5_1_to_7_of_sources
#check Helmholtz.Simple.Upper.Uniform.lemma_5_2_actual
#check Helmholtz.Simple.Upper.Incoming.Boundary.common_circle_exists
#check Helmholtz.Simple.Upper.Incoming.Boundary.lemma_5_3
#check Helmholtz.Simple.Upper.Incoming.Boundary.lemmas_5_1_to_4
#check Helmholtz.Interfaces.RayForms.Disk.lemma_5_5_disk
#check Helmholtz.Interfaces.RayForms.lemma_5_5_at_collar
#check Helmholtz.Simple.Upper.Uniform.arc_and_disk
#check Helmholtz.Simple.Upper.Uniform.ShortArcs.derivatives
#check Helmholtz.Simple.Upper.Uniform.lemma_5_6
#check Helmholtz.Simple.Upper.Uniform.lemma_5_7_hilbert_schmidt
#check Helmholtz.Simple.Upper.Uniform.lemma_5_7
#check Helmholtz.Simple.Upper.Uniform.NormalTests.linf
#check Helmholtz.Main.Paper.angular_pair
#check Helmholtz.Main.Paper.no_better_tail
#check Helmholtz.Main.lemma_5_9_exact
#check Helmholtz.Concentration.P1S5Geometry.lemma_5_9_measurable
#check Helmholtz2D.Signs.signs
#check Helmholtz.Instability.P1HS.Cone.Manuscript.manuscript_lens_estimates
#check Helmholtz.Instability.P1HS.Cone.Manuscript.odd_window
#check Helmholtz.Instability.P1HS.Cone.Manuscript.displacement_jet
#check Helmholtz.Instability.P1HS.Cone.WFC1.odd_on_disk
#check Helmholtz.Instability.P1HS.Cone.Manuscript.generator_range
#check Helmholtz.Instability.P1HS.Cone.Manuscript.GeneratorRange.physical_bound
#check Helmholtz.Instability.P1HS.Cone.Manuscript.generator_jet
#check Helmholtz.Instability.P1HS.Cone.lens_generator
#check Helmholtz.Concentration.Lines.lemma_B_1_nontrivial
#check Helmholtz.Concentration.Lines.finite_area_goal
#check Helmholtz.Concentration.BTwo.Ge.BVP.lemma_B_2_all_roots
#check Helmholtz.Concentration.BTwo.Ge.BVP.lemma_B_2_value_at_one
#check Helmholtz.Concentration.BTwo.Ge.BVP.lemma_B_2_all_degrees
#check Helmholtz.Concentration.BTwo.Ge.BVP.lemma_B_2_from_calculus
#check Helmholtz.Concentration.BTwo.Ge.BVP.smooth_contraction

-- Deferred kernel dependency queries for indexed statements.
#print axioms Helmholtz.Main.Paper.physical_nontrapping
#print axioms Helmholtz.Main.family_c11
#print axioms Helmholtz.Main.prior_c11
#print axioms Helmholtz.Main.prior_h52
#print axioms Helmholtz.Main.physical_errors
#print axioms Helmholtz.Instability.P1HS.Cone.section_one_results
#print axioms Helmholtz.Main.theorem_1_1_physical
#print axioms Helmholtz.Main.PaperRates.fixed
#print axioms Helmholtz.Main.PaperRates.moving
#print axioms Helmholtz.Main.Paper.uniform_nontrapping
#print axioms Helmholtz.Main.Paper.independent_costs
#print axioms Helmholtz.Main.Paper.sharp_observations
#print axioms Helmholtz.Main.Paper.optimal_pairs
#print axioms Helmholtz.Main.Paper.precise_band
#print axioms Helmholtz.Main.theorem_1_2
#print axioms Helmholtz.Main.simple_part
#print axioms Helmholtz.Main.Paper.optimality
#print axioms Helmholtz.Main.Paper.all_scales
#print axioms Helmholtz.Main.OpticalAudit.geometry
#print axioms Helmholtz.Main.OpticalAudit.compact_escape
#print axioms Helmholtz.Main.OpticalAudit.jacobi
#print axioms Helmholtz.Main.OpticalAudit.regular
#print axioms Helmholtz.Instability.P1HS.Cone.theorem_1_3
#print axioms Helmholtz.Main.Paper.instability
#print axioms Helmholtz.Main.Paper.obstruction
#print axioms Helmholtz.Main.WindowObstruction.dyadic
#print axioms Helmholtz.Main.Paper.section_one
#print axioms Helmholtz.Main.OpticalAudit.focal
#print axioms Helmholtz.Main.OpticalAudit.uniform_jets
#print axioms Helmholtz.Main.OpticalAudit.jet_bound
#print axioms Helmholtz.Instability.P1HS.Cone.corollary_1_1
#print axioms Helmholtz.Main.Paper.fixed_background
#print axioms Helmholtz.Main.SectionTwo.lemma_2_1_family
#print axioms Helmholtz.Main.SectionTwo.closure_no_reverse
#print axioms Helmholtz.Main.SectionTwo.uniform_escape
#print axioms Helmholtz.Main.SectionTwo.optical_separation
#print axioms Helmholtz.Main.SectionTwo.flow
#print axioms Helmholtz.Concentration.Shortening.Rounding.Coarse.lemma_2_1
#print axioms Helmholtz.Main.SectionTwo.lemma_2_2_family
#print axioms Helmholtz.Main.SectionTwo.observed_cut
#print axioms Helmholtz.Main.SectionTwo.cuts
#print axioms Helmholtz.Main.SectionTwo.bounded
#print axioms Helmholtz.WaveWindow.Control.lemma_2_2
#print axioms Helmholtz.Main.SectionTwo.lemma_2_3_measured
#print axioms Helmholtz.Main.SectionTwo.comparison
#print axioms Helmholtz.Direct.Comparison.lemma_2_3
#print axioms Helmholtz.Main.SectionThree.closure_to_data
#print axioms Helmholtz.Main.SectionThree.estimates
#print axioms Helmholtz.WFA2.entire_from_tests
#print axioms Helmholtz.Direct.Comparison.graph_lift
#print axioms Helmholtz.Main.SectionThree.physical
#print axioms Helmholtz.Main.SectionThree.operator_approximation
#print axioms Helmholtz.Direct.Comparison.lemma_3_2_intrinsic
#print axioms Helmholtz.Main.SectionThree.observed
#print axioms Helmholtz.Main.SectionThree.measured
#print axioms Helmholtz.Direct.Comparison.proposition_3_3
#print axioms Helmholtz.Direct.Comparison.corollary_3_1
#print axioms Helmholtz.Main.Paper.physical_blocks
#print axioms Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.Rules.reduce
#print axioms Helmholtz.Main.PaperRates.proposition_4_1
#print axioms Helmholtz.Nontrapping.ShellGain.Annulus.general
#print axioms Helmholtz.Main.Evaluation.ComplexProfile.lemma_4_2_complex
#print axioms Helmholtz.Main.Evaluation.lemma_4_2_general
#print axioms Helmholtz.Main.Evaluation.lemma_4_2
#print axioms Helmholtz.P1S4Global.rapid
#print axioms Helmholtz.P1S4Resolvent.uncut
#print axioms Helmholtz.Nontrapping.ShellGain.Arc.Experiment.lemma_4_3
#print axioms Helmholtz.Nontrapping.ShellGain.Arc.lemmas_4_3_and_4_8
#print axioms Helmholtz.Nontrapping.ShellGain.Arc.Experiment.lemma_4_3_kernel
#print axioms Helmholtz.Main.Evaluation.all_real_orders
#print axioms Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap.shared_clock
#print axioms Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap.physical_window
#print axioms Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap.field_tail
#print axioms Helmholtz.Nontrapping.ShellGain.Early.lemma_4_4
#print axioms Helmholtz.Nontrapping.ShellGain.Early.CutoffExtension.lemma_4_4_complex
#print axioms Helmholtz.Nontrapping.ShellGain.Early.CutoffExtension.real_case
#print axioms Helmholtz.P1S4Moving.Calculus.short
#print axioms Helmholtz.P1S4Actual.short_one
#print axioms Helmholtz.Nontrapping.ShellGain.Arc.FullDiskRows.normalized
#print axioms Helmholtz.Nontrapping.ShellGain.Measured.common_observation
#print axioms Helmholtz.Nontrapping.ShellGain.Arc.lemma_4_5
#print axioms Helmholtz.Nontrapping.ShellGain.Arc.Experiment.full_disk
#print axioms Helmholtz.Nontrapping.ShellGain.Measured.ComplexGram.Unweighted.literal
#print axioms Helmholtz.Nontrapping.ShellGain.Measured.ComplexGram.lemma_4_6_band
#print axioms Helmholtz.Nontrapping.ShellGain.Measured.ComplexGram.lemma_4_6_paper
#print axioms Helmholtz.Nontrapping.ShellGain.Measured.lemma_4_6_physical
#print axioms Helmholtz.Nontrapping.ShellGain.Measured.MeasuredFamily.joint
#print axioms Helmholtz.Nontrapping.ShellGain.Measured.ComplexGram.lemma_4_6_complex
#print axioms Helmholtz.Nontrapping.ShellGain.Arc.Experiment.lemma_4_6
#print axioms Helmholtz.Nontrapping.ShellGain.Late.gram_of_diagonal
#print axioms Helmholtz.Nontrapping.ShellGain.Measured.lemma_4_7
#print axioms Helmholtz.Nontrapping.ShellGain.Measured.lemmas_4_6_to_8
#print axioms Helmholtz.Nontrapping.ShellGain.Measured.lemma_4_7_paper
#print axioms Helmholtz.Nontrapping.ShellGain.Measured.PaperFamily.for_profile
#print axioms Helmholtz.Nontrapping.ShellGain.Measured.PaperAt.samples
#print axioms Helmholtz.Nontrapping.ShellGain.Measured.lemma_4_7_complex
#print axioms Helmholtz.Nontrapping.ShellGain.Measured.lemma_4_7_experiment
#print axioms Helmholtz.Nontrapping.ShellGain.Measured.mixed
#print axioms Helmholtz.Nontrapping.ShellGain.Arc.lemma_4_8
#print axioms Helmholtz.Nontrapping.ShellGain.Arc.lemma_4_8_paper
#print axioms Helmholtz.Nontrapping.ShellGain.Arc.pinned_plan
#print axioms Helmholtz.Nontrapping.ShellGain.Late.LongJets.literal
#print axioms Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap.shared_plateau
#print axioms Helmholtz.Nontrapping.ShellGain.Late.Stage.rapid_annulus
#print axioms Helmholtz.Nontrapping.ShellGain.Late.exact_product_path
#print axioms Helmholtz.Nontrapping.uniform_kernel_iteration
#print axioms Helmholtz.Simple.Upper.Incoming.Boundary.section_five_all_families
#print axioms Helmholtz.Optimality.AngularParity.Disk.Wide.lemma_5_1
#print axioms Helmholtz.Simple.Upper.Incoming.Boundary.lemmas_5_1_to_7_of_sources
#print axioms Helmholtz.Simple.Upper.Uniform.lemma_5_2_actual
#print axioms Helmholtz.Simple.Upper.Incoming.Boundary.common_circle_exists
#print axioms Helmholtz.Simple.Upper.Incoming.Boundary.lemma_5_3
#print axioms Helmholtz.Simple.Upper.Incoming.Boundary.lemma_5_4_class
#print axioms Helmholtz.Simple.Upper.Incoming.Boundary.lemmas_5_1_to_4
#print axioms Helmholtz.Interfaces.RayForms.Disk.lemma_5_5_disk
#print axioms Helmholtz.Interfaces.RayForms.lemma_5_5_at_collar
#print axioms Helmholtz.Interfaces.RayForms.lemma_5_5_family
#print axioms Helmholtz.Simple.Upper.Uniform.arc_and_disk
#print axioms Helmholtz.Simple.Upper.Uniform.ShortArcs.derivatives
#print axioms Helmholtz.Simple.Upper.Uniform.lemma_5_6
#print axioms Helmholtz.Simple.Upper.Uniform.short_and_stationary
#print axioms Helmholtz.Simple.Upper.Uniform.lemma_5_7_hilbert_schmidt
#print axioms Helmholtz.Simple.Upper.Uniform.lemma_5_7
#print axioms Helmholtz.Simple.Upper.Uniform.NormalTests.linf
#print axioms Helmholtz.Main.Paper.angular_pair
#print axioms Helmholtz.Main.Paper.no_better_tail
#print axioms Helmholtz.Main.lemma_5_8_physical
#print axioms Helmholtz.Main.Paper.sharp_tails
#print axioms Helmholtz.Main.lemma_5_9_exact
#print axioms Helmholtz.Main.lemma_5_9_physical
#print axioms Helmholtz.Concentration.P1S5Geometry.lemma_5_9_measurable
#print axioms Helmholtz2D.Signs.signs
#print axioms Helmholtz.Instability.P1HS.Cone.Manuscript.manuscript_lens_estimates
#print axioms Helmholtz.Instability.P1HS.Cone.Manuscript.odd_window
#print axioms Helmholtz.Instability.P1HS.Cone.Manuscript.displacement_jet
#print axioms Helmholtz.Instability.P1HS.Cone.lens_estimates
#print axioms Helmholtz.Instability.P1HS.Cone.WFC1.odd_on_disk
#print axioms Helmholtz.Instability.P1HS.Cone.Manuscript.generator_range
#print axioms Helmholtz.Instability.P1HS.Cone.Manuscript.GeneratorRange.physical_bound
#print axioms Helmholtz.Instability.P1HS.Cone.Manuscript.generator_jet
#print axioms Helmholtz.Instability.P1HS.Cone.lens_generator
#print axioms Helmholtz.Concentration.Lines.lemma_B_1_nontrivial
#print axioms Helmholtz.Concentration.Lines.finite_area_goal
#print axioms Helmholtz.Concentration.BTwo.Ge.BVP.lemma_B_2_all_roots
#print axioms Helmholtz.Concentration.BTwo.Ge.BVP.lemma_B_2_value_at_one
#print axioms Helmholtz.Concentration.BTwo.Ge.BVP.lemma_B_2_all_degrees
#print axioms Helmholtz.Concentration.BTwo.Ge.BVP.lemma_B_2_from_calculus
#print axioms Helmholtz.Concentration.BTwo.Ge.BVP.smooth_contraction
