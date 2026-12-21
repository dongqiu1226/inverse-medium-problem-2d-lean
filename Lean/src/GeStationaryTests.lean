import GeStationaryPointwise

/-!
Lemma 5.7, lines 1851–1861. Classification C.
The amplitude g is a true compactly supported real test function,
v an L² class on the plane. All tests are integrable on the larger
disk. Norms of v are taken with respect to plane Lebesgue measure.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real ComplexConjugate

abbrev Input := Lp ℝ 2 (volume : Measure Plane)

def normalKernel (F : Optics) (q : PairX) := 2 / F.jacobi q

def observed (F : Optics) (R L k : ℝ) (v : Scalar) :=
  Z (interior R) (edgeMeasure L) (F.field R k false) k v

theorem observation_edge_finite (L : ℝ) : IsFiniteMeasure (edgeMeasure L) :=
  ⟨by simp [edgeMeasure,Measure.restrict_apply]⟩

theorem observation_disk_finite (R : ℝ) : IsFiniteMeasure (interior R) := by
  constructor
  simp only [interior,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top

theorem square_test (R : ℝ) (v : Input) : Test (interior R) v := by
  letI := observation_disk_finite R
  exact ⟨(Lp.stronglyMeasurable v).measurable,
    ((Lp.memLp v).restrict (ball (0:Plane) R)).integrable (by norm_num)⟩

theorem compact_test (R : ℝ) {g : Scalar} (hg : Continuous g)
    (hs : HasCompactSupport g) : Test (interior R) g :=
  ⟨hg.measurable,(hg.integrable_of_hasCompactSupport hs).restrict⟩

theorem observed_nonneg (F : Optics) (R L k : ℝ) (v : Scalar) :
    0 ≤ observed F R L k v := by unfold observed Z; positivity

theorem test_riesz_nonneg (R : ℝ) (g : Scalar) : 0 ≤ riesz R g :=
  integral_nonneg fun _ ↦ div_nonneg (abs_nonneg _) (norm_nonneg _)

theorem model_pairing (F : Optics) (R : ℝ) (g v : Scalar) :
    pairing (interior R) (model F true false) g v =
      (32*π)⁻¹ * pairing (interior R) (normalKernel F) g v := by
  unfold pairing
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  simp only [formIntegrand,normal_model,normalKernel]
  ring

variable {ι : Type} [Fintype ι] {F : Optics} {R L k : ℝ} {χ : Cuts ι}
  {σ τ : Bool} {g v : Scalar}

theorem compare_model (hi : finiteForm R (physicalKernel F R L k χ σ τ) g v)
    (he : finiteForm R (deviation F R L k χ σ τ) g v) :
    finiteForm R (model F σ τ) g v ∧
    pairing (interior R) (model F σ τ) g v =
      pairing (interior R) (physicalKernel F R L k χ σ τ) g v -
        pairing (interior R) (deviation F R L k χ σ τ) g v := by
  have hf : formIntegrand (model F σ τ) g v = fun q ↦
      formIntegrand (physicalKernel F R L k χ σ τ) g v q -
      formIntegrand (deviation F R L k χ σ τ) g v q := by
    funext q
    unfold formIntegrand deviation
    ring
  unfold finiteForm at *
  unfold pairing
  rw [hf,integral_sub hi he]
  exact ⟨hi.sub he,rfl⟩

#print axioms observation_edge_finite
#print axioms observation_disk_finite
#print axioms square_test
#print axioms compact_test
#print axioms observed_nonneg
#print axioms test_riesz_nonneg
#print axioms model_pairing
#print axioms compare_model
end Helmholtz.Paper.Stationary
end
