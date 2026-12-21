import P1S5FlightMap

/-!
Class C. Lemma 5.5, source/main.tex 1678–1684.
The Jacobian is required only for the endpoint region containing
the rays that meet the support. It can be set equal to zero
outside the corresponding incoming region.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ENNReal
set_option maxHeartbeats 1400000

structure EndpointChange (b : ℝ) where
  endpoint : ℝ × ℝ → ℝ × ℝ
  weight : ℝ × ℝ → ℝ
  region : Set (ℝ × ℝ)
  C : ℝ
  bound : ∀ q, 0 ≤ weight q ∧ weight q ≤ C
  pos : 0 < C
  measurable : Measurable endpoint
  measurable_weight : Measurable weight
  measurable_region : MeasurableSet region
  law : Measure.map endpoint ((incomingMeasure b).withDensity
      (fun q => ENNReal.ofReal (weight q))) = (boundaryMeasure b).restrict region

variable {b : ℝ} {f g : ℝ × ℝ → ℝ}

theorem EndpointChange.transport (E : EndpointChange b)
    (hf : Measurable f) (hz : ∀ x ∉ E.region, f x = 0) :
    (∫ x, f x ∂boundaryMeasure b) =
      ∫ q, E.weight q * f (E.endpoint q) ∂incomingMeasure b := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,← E.law,
    integral_map E.measurable.aemeasurable hf.aestronglyMeasurable]
  have ht : ∀ᵐ q ∂incomingMeasure b, ENNReal.ofReal (E.weight q) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul E.measurable_weight.ennreal_ofReal ht]
  apply integral_congr_ae
  filter_upwards with q
  rw [smul_eq_mul,ENNReal.toReal_ofReal (E.bound q).1]

theorem EndpointChange.pull_test (E : EndpointChange b)
    (hg : Continuous g) (hk : HasCompactSupport g) :
    ∃ k : InData b, ∀ᵐ q ∂incomingMeasure b, k q = -E.weight q * g (E.endpoint q) := by
  let : IsFiniteMeasure (incomingMeasure b) := finite_incoming b
  obtain ⟨A,hA⟩ := (show IsCompact (tsupport g) from hk).exists_bound_of_continuousOn
    hg.continuousOn
  let k := fun q => -E.weight q * g (E.endpoint q)
  have hm : Measurable k := E.measurable_weight.neg.mul (hg.measurable.comp E.measurable)
  have hp : MemLp k 2 (incomingMeasure b) := by
    apply (memLp_const (E.C * |A|)).mono' hm.aestronglyMeasurable
    filter_upwards with q
    rw [show k q = -E.weight q * g (E.endpoint q) from rfl,norm_mul,norm_neg,
      Real.norm_of_nonneg (E.bound q).1]
    apply mul_le_mul (E.bound q).2 _ (norm_nonneg _) E.pos.le
    by_cases h : g (E.endpoint q) = 0
    · rw [h,norm_zero]; exact abs_nonneg _
    exact (hA _ (subset_tsupport _ h)).trans (le_abs_self _)
  exact ⟨hp.toLp k,hp.coeFn_toLp⟩

#print axioms EndpointChange.transport
#print axioms EndpointChange.pull_test
end Helmholtz.Interfaces.RayForms
end
