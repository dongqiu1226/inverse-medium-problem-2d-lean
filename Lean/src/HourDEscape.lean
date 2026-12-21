import HourDOptics

/-! A radial criterion for the closure hypothesis. Use optical geodesic
time throughout. The derivative of m⟪x,v⟫ along a unit speed curve equals
(2m+Dm[x])‖v‖²/2. The criterion passes to C¹ limits pointwise. -/
noncomputable section
open Set Filter
open scoped Topology
open Helmholtz.Data (Medium Plane)
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Concentration.Shortening.Rounding.Mollify (acceleration)
namespace Helmholtz.HourD

def momentRay (m : Plane → ℝ) (z : ℝ → Plane × Plane) (t : ℝ) :=
  m (z t).1 * inner ℝ (z t).1 (z t).2

variable {m : Plane → ℝ} {z : ℝ → Plane × Plane}

theorem ray_growth (hd : ContDiff ℝ 1 m) (hz : geodesic m z)
    (he : ∀ t, m (z t).1 * ‖(z t).2‖^2 = 1) (t : ℝ) :
    HasDerivAt (momentRay m z)
      ((2*m (z t).1 + fderiv ℝ m (z t).1 (z t).1) * ‖(z t).2‖^2/2) t := by
  obtain ⟨hx,hv⟩ := hz t
  have hg := ((hd.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hx).mul
    (hx.inner ℝ hv)
  have hn : m (z t).1 ≠ 0 := left_ne_zero_of_mul (by rw [he]; norm_num :
    m (z t).1 * ‖(z t).2‖^2 ≠ 0)
  convert! hg using 1
  simp only [Function.comp_apply,real_inner_self_eq_norm_sq,acceleration,inner_sub_right,
    real_inner_smul_right,force_inner]
  field_simp
  <;> ring

theorem ray_monotone (hd : ContDiff ℝ 1 m) (hz : geodesic m z)
    (he : ∀ t, m (z t).1 * ‖(z t).2‖^2 = 1)
    (hb : ∀ x, 1 ≤ 2*m x + fderiv ℝ m x x)
    {B : ℝ} (hB : 0 < B) (hu : ∀ x, m x ≤ B) :
    Monotone (fun t => momentRay m z t - t/(2*B)) := by
  apply monotone_scalar
  intro t
  refine ⟨_,(ray_growth hd hz he t).sub ((hasDerivAt_id' t).div_const (2*B)),?_⟩
  apply sub_nonneg.mpr
  have hi : 1 ≤ B*‖(z t).2‖^2 :=
    (he t).symm.trans_le (mul_le_mul_of_nonneg_right (hu _) (sq_nonneg _))
  have hj := mul_le_mul_of_nonneg_right (hb (z t).1) (sq_nonneg ‖(z t).2‖)
  apply (div_le_iff₀ (by positivity : 0 < 2*B)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hj hB.le]

theorem ray_bound {B R : ℝ} (hB : 0 < B) (hu : ∀ x, m x ≤ B)
    (he : ∀ t, m (z t).1 * ‖(z t).2‖^2 = 1) (t : ℝ) (hr : ‖(z t).1‖ ≤ R) :
    |momentRay m z t| ≤ R*(1+B) := by
  have hp : 0 < m (z t).1 := pos_of_mul_pos_left
    (show 0 < m (z t).1 * ‖(z t).2‖^2 by rw [he]; norm_num) (sq_nonneg _)
  have hvel : m (z t).1*‖(z t).2‖ ≤ 1+B := by
    nlinarith [mul_nonneg hp.le (sq_nonneg (‖(z t).2‖-1)),he t,hu (z t).1]
  rw [momentRay,abs_mul,abs_of_pos hp]
  calc
    _ ≤ m (z t).1 * (‖(z t).1‖*‖(z t).2‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hp.le
    _ = ‖(z t).1‖ * (m (z t).1*‖(z t).2‖) := by ring
    _ ≤ _ := mul_le_mul hr hvel (by positivity) ((norm_nonneg _).trans hr)

theorem radial_nontrapping (hd : ContDiff ℝ 1 m) (hf : flatOutside m 1)
    (hb : ∀ x, 1 ≤ 2*m x + fderiv ℝ m x x) :
    Concentration.Shortening.Rounding.Coarse.Nontrapping m := by
  intro Z hz he K hK
  obtain ⟨b,hb'⟩ := (isCompact_closedBall (0:Plane) 1).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  let B := max 1 b
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hu (x : Plane) : m x ≤ B := by
    rcases le_or_gt ‖x‖ 1 with hx|hx
    · exact (le_abs_self _).trans ((hb' x (by simpa [Metric.mem_closedBall] using hx)).trans
        (le_max_right _ _))
    rw [hf x hx]
    exact le_max_left _ _
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (fun x : Plane => x) K)
  have hmono := ray_monotone hd hz he hb hB hu
  let M := R*(1+B)
  have hbound (t) (ht : (Z t).1 ∈ K) := abs_le.mp (ray_bound hB hu he t (hR _ ht))
  constructor
  · filter_upwards [eventually_ge_atTop (0:ℝ),
      eventually_gt_atTop ((M-momentRay m Z 0)*(2*B))] with t ht hs
    intro h
    have hm := hmono ht
    have hl := (lt_div_iff₀ (by positivity : 0 < 2*B)).mpr hs
    dsimp only [M] at hl
    simp only [zero_div,sub_zero] at hm
    linarith [(hbound t h).2]
  · filter_upwards [eventually_le_atBot (0:ℝ),
      eventually_lt_atBot ((-M-momentRay m Z 0)*(2*B))] with t ht hs
    intro h
    have hm := hmono ht
    have hl := (div_lt_iff₀ (by positivity : 0 < 2*B)).mpr hs
    dsimp only [M] at hl
    simp only [zero_div,sub_zero] at hm
    linarith [(hbound t h).1]

theorem radial_escape {A : Set Medium}
    (hb : ∀ u ∈ A, ∀ x, 1 ≤ 2*u.n x + fderiv ℝ u.n x x) : Escapes A := by
  rintro n hn ⟨u,hu,ht⟩
  apply radial_nontrapping hn (flat_limit ht)
  intro x
  have hv : Tendsto (fun i => fderiv ℝ (u i).n x x) atTop (𝓝 (fderiv ℝ n x x)) :=
    ((ContinuousLinearMap.apply ℝ ℝ x).continuous.tendsto _).comp (limit_derivative ht x)
  exact ge_of_tendsto (((limit_value ht x).const_mul 2).add hv)
    (Eventually.of_forall fun i => hb _ (hu i) x)

#print axioms radial_escape
end Helmholtz.HourD
end
