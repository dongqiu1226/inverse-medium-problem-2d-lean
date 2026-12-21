import ScAngularTensor

/-!
Lemmas 4.6–4.7. Identify the vector-valued space of two
angular variables and continuous energy. Spatial compactness
produces a bounded measurement operator at each fixed h. No
h-uniform norm estimate enters this construction.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open ContinuousLinearMap


def bandMeasure (a b : ℝ) := (volume : Measure ℝ).restrict (Icc (a^2) (b^2))

abbrev BandData (a b : ℝ) := Lp TwoAngles 2 (bandMeasure a b)

theorem finite_band (a b : ℝ) : IsFiniteMeasure (bandMeasure a b) := by
  unfold bandMeasure
  infer_instance

theorem square_lp {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (v : Lp H 2 μ) : ‖v‖^2 = ∫ t, ‖v t‖^2 ∂μ := by
  have H (x : Lp H 2 μ) : (inner ℂ x x).re = ‖x‖^2 := by
    rw [inner_self_eq_norm_sq_to_K]; simp [pow_two]
  rw [← H v,L2.inner_def]
  have hi := L2.integrable_inner (𝕜 := ℂ) v v
  change Complex.reCLM (∫ t, inner ℂ (v t) (v t) ∂μ) = _
  rw [← Complex.reCLM.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with t
  change (inner ℂ (v t) (v t)).re = _
  rw [inner_self_eq_norm_sq_to_K]; simp [pow_two]

theorem band_control {a b D : ℝ} (hd : 0 ≤ D) (v : BandData a b)
    (hb : ∀ᵐ E ∂bandMeasure a b, ‖v E‖ ≤ D) :
    ‖v‖ ≤ Real.sqrt ((bandMeasure a b) univ).toReal * D := by
  letI := finite_band a b
  apply le_of_sq_le_sq _ (by positivity)
  rw [square_lp,mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg]
  have hi : Integrable (fun _ : ℝ ↦ D^2) (bandMeasure a b) := integrable_const _
  calc
    _ ≤ ∫ _ : ℝ, D^2 ∂bandMeasure a b := by
      apply integral_mono_ae (Lp.memLp v).norm.integrable_sq hi
      filter_upwards [hb] with t ht
      exact pow_le_pow_left₀ (norm_nonneg _) ht 2
    _ = _ := by rw [integral_const,smul_eq_mul]; rfl

variable {F : Plane × ℝ → TwoAngles}

theorem band_lift (a b : ℝ) (hc : Continuous F) :
    ∃ K : Plane → BandData a b, ∀ x : Plane,
      ∀ᵐ E ∂bandMeasure a b, K x E = F (x,E) := by
  have h (x : Plane) : MemLp (fun E ↦ F (x,E)) 2 (bandMeasure a b) := by
    have h' : Continuous (fun E ↦ F (x,E)) := by fun_prop
    rw [memLp_two_iff_integrable_sq_norm h'.aestronglyMeasurable]
    exact (h'.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  exact ⟨fun x ↦ (h x).toLp _,fun x ↦ (h x).coeFn_toLp⟩

set_option maxHeartbeats 800000 in
theorem band_continuous {a b : ℝ} (hc : Continuous F)
    {K : Plane → BandData a b}
    (hk : ∀ x, ∀ᵐ E ∂bandMeasure a b, K x E = F (x,E)) : Continuous K := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.continuousAt_iff.mpr
  intro e he
  let M := Real.sqrt ((bandMeasure a b) univ).toReal
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  let ε := e/(M+1)
  have hp : 0 < ε := by unfold ε; positivity
  have hsmall : M*ε < e := by
    have h : (M+1)*ε = e := by unfold ε; field_simp [(by positivity : M+1 ≠ 0)]
    linarith
  let S := Metric.closedBall x 1 ×ˢ Icc (a^2) (b^2)
  have hS : IsCompact S := (isCompact_closedBall x 1).prod isCompact_Icc
  obtain ⟨r,hr,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hS.uniformContinuousOn_of_continuous hc.continuousOn) ε hp
  refine ⟨min r 1,lt_min hr zero_lt_one,?_⟩
  intro y hy
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ hsmall
  apply band_control hp.le
  have hi : ∀ᵐ E ∂bandMeasure a b, E ∈ Icc (a^2) (b^2) := ae_restrict_mem measurableSet_Icc
  filter_upwards [hi,hk x,hk y,Lp.coeFn_sub (K y) (K x)] with E hE hx hy' hs
  rw [hs,Pi.sub_apply,hx,hy',← dist_eq_norm]
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hy
  apply le_of_lt
  apply hu (y,E) (show (y,E) ∈ S from ⟨Metric.mem_closedBall.mpr h2.le,hE⟩)
    (x,E) (show (x,E) ∈ S from ⟨Metric.mem_closedBall.mpr (by simp),hE⟩)
  rw [Prod.dist_eq,dist_self,max_eq_left (dist_nonneg : 0 ≤ dist y x)]
  exact h1

theorem compact_band_rows (a b : ℝ) (hc : Continuous F)
    {S : Set Plane} (hs : IsCompact S) (hk : ∀ x ∉ S, ∀ E, F (x,E) = 0) :
    ∃ K : Plane → BandData a b, boundedRow K ∧
      ∀ x, ∀ᵐ E ∂bandMeasure a b, K x E = F (x,E) := by
  obtain ⟨K,hK⟩ := band_lift a b hc
  have hC := band_continuous hc hK
  have h0 (x : Plane) (hx : x ∉ S) : K x = 0 := by
    apply Lp.ext
    filter_upwards [hK x,Lp.coeFn_zero TwoAngles 2 (bandMeasure a b)] with E h h'
    rw [h,h',Pi.zero_apply,hk x hx]
  have hu : HasCompactSupport (fun x ↦ ‖K x‖^2) := by
    apply hs.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hs.isClosed
    intro x hx
    by_contra hn
    exact hx (by simp [h0 x hn])
  exact ⟨K,⟨hC.aestronglyMeasurable,(hC.norm.pow 2).integrable_of_hasCompactSupport hu⟩,hK⟩

#print axioms finite_band
#print axioms square_lp
#print axioms band_control
#print axioms band_lift
#print axioms band_continuous
#print axioms compact_band_rows

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
