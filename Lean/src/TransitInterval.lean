import RayPrimitive

/- Lemma 5.9. A comparison for the actual infimum over the closed
one-third disk. The same primitive is used for every competing path
and for the straight segment. This controls the quadratic error. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Lines.Endpoint
open CircleChart
open BTwo Metric

def linearMetric (f : Plane → ℝ) : MetricJet :=
  fun j z => if j = 0 then 1 else if j = 1 then f z else 0

theorem linearMetric_eval (f : Plane → ℝ) (a : ℝ) (x : Plane) :
    metricValue (linearMetric f) 1 x a = 1+a*f x := by
  simp [metricValue,Finset.sum_range_succ,linearMetric]

def transit (f : Plane → ℝ) (a : ℝ) (z w : Plane) : ℝ :=
  diskDistance (linearMetric f) 1 z w a

def firstVariation (f : Plane → ℝ) (z w : Plane) : ℝ :=
  ‖w-z‖/2 * ∫ t in (0:ℝ)..1, f (chord z w t)

theorem unit_direction {z w : Plane} (hne : z ≠ w) :
    ∃ e : Plane, ‖e‖ = 1 ∧ ‖w-z‖ • e = w-z ∧ inner ℝ e (w-z) = ‖w-z‖ := by
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  let e := ‖w-z‖⁻¹ • (w-z)
  have he : ‖e‖ = 1 := by
    unfold e
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
  have hv : ‖w-z‖ • e = w-z := smul_inv_smul₀ hn.ne' _
  refine ⟨e,he,hv,?_⟩
  calc
    _ = inner ℝ e (‖w-z‖ • e) := by rw [hv]
    _ = _ := by rw [real_inner_smul_right,real_inner_self_eq_norm_sq,he]; ring

theorem transit_comparison {f : Plane → ℝ} (hf : ContDiff ℝ 1 f)
    {B : ℝ} (hB : ∀ x, ‖fderiv ℝ f x‖ ≤ B) (hs : tsupport f ⊆ K)
    {z w : Plane} (hz : z ∈ K) (hw : w ∈ K) (hne : z ≠ w)
    {a : ℝ} (ha : ∀ x ∈ K, 1/2 ≤ 1+a*f x) :
    (‖w-z‖ + a * firstVariation f z w) / (1+2*B^2*a^2) ≤ transit f a z w ∧
    transit f a z w ≤ ‖w-z‖ + a * firstVariation f z w := by
  obtain ⟨e,he,hv,hip⟩ := unit_direction hne
  let p := halfRay f e
  have hp := halfRay_regular hf hB e
  have hF : 0 < 1 + 2*B^2*a^2 := by positivity
  have hcont : ContinuousOn (fun x => metricValue (linearMetric f) 1 x a) K := by
    simp_rw [linearMetric_eval]
    exact (continuous_const.add (continuous_const.mul hf.continuous)).continuousOn
  have hl (x : Plane) (hx : x ∈ K) (v : Plane) :
      flux p e a x v ≤ (1+2*B^2*a^2) *
        (Real.sqrt (metricValue (linearMetric f) 1 x a) * ‖v‖) := by
    rw [linearMetric_eval]
    have h := curve_minorant (p := p) (x := x) (u := a) (a := f x)
      (C := 0) (G := 2*B^2) le_rfl (by positivity) he (ha x hx)
      (by simp) (halfRay_transport hf hB hs he hx) (halfRay_gradient hf hB e x) v
    simpa only [zero_add] using h
  have hu (x : Plane) (hx : x ∈ K) :
      Real.sqrt (metricValue (linearMetric f) 1 x a) * ‖w-z‖ ≤ flux p e a x (w-z) + 0 := by
    rw [linearMetric_eval]
    have h := chord_majorant (p := p) (x := x) (u := a) (a := f x) (C := 0)
      (norm_nonneg _) he hv (ha x hx) (by simp) (halfRay_transport hf hB hs he hx)
    simpa using h
  have h := compare_distance hz hw hp e hF hcont hl hu
  have hq : halfRay f e w - halfRay f e z = firstVariation f z w :=
    halfRay_segment hf hB hs he hv hz hw
  simpa only [hip,hq,add_zero,transit] using h

/-- The common one-sided interval gives a two-medium bound without
doubling its length. Both metrics are evaluated at the same endpoints. -/
theorem opposite_transit {f : Plane → ℝ} (hf : ContDiff ℝ 1 f)
    {B : ℝ} (hB : ∀ x, ‖fderiv ℝ f x‖ ≤ B) (hs : tsupport f ⊆ K)
    {z w : Plane} (hz : z ∈ K) (hw : w ∈ K) (hne : z ≠ w)
    {a : ℝ} (ha : ∀ x ∈ K, |a*f x| ≤ 1/2) (hzero : firstVariation f z w = 0) :
    |transit f a z w - transit f (-a) z w| ≤ 2*B^2*a^2 * ‖w-z‖ := by
  have hp := transit_comparison hf hB hs hz hw hne (a := a)
    (fun x hx => by linarith [(abs_le.mp (ha x hx)).1])
  have hn := transit_comparison hf hB hs hz hw hne (a := -a)
    (fun x hx => by linarith [(abs_le.mp (ha x hx)).2])
  rw [hzero,mul_zero,add_zero] at hp
  rw [hzero,mul_zero,add_zero,neg_sq] at hn
  let E := 2*B^2*a^2
  have he : 0 ≤ E := by unfold E; positivity
  have hsmall : ‖w-z‖ - E * ‖w-z‖ ≤ ‖w-z‖ / (1+E) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg E) (norm_nonneg (w-z))]
  have h₀ := hsmall.trans hp.1
  have h₁ := hsmall.trans hn.1
  change |transit f a z w - transit f (-a) z w| ≤ E * ‖w-z‖
  exact abs_le.mpr ⟨by linarith [hn.2],by linarith [hp.2]⟩

#print axioms linearMetric_eval
#print axioms unit_direction
#print axioms transit_comparison
#print axioms opposite_transit
end Helmholtz.Concentration.Lines.Endpoint
end
