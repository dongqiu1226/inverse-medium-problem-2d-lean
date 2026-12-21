import NextB2Heat

/-! Real interpolation with the rational kernel (w²+t²)⁻¹.
The scale parameter is allowed to have either sign. Its value zero
will be discarded on a null set only for the heat decomposition. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open MeasureTheory Filter
open scoped Real
set_option maxHeartbeats 1900000

def denom (t : ℝ) (ξ : Plane) := Real.sqrt ((weight ξ)^2+t^2)
def base (t : ℝ) := Real.sqrt (1+t^2)
def slice (k : ℕ) (v : Contrast) (t : ℝ) (ξ : Plane) := graph k v ξ / denom t ξ

theorem base_pos (t : ℝ) : 0 < base t := by unfold base;positivity
theorem denom_weight (t : ℝ) (ξ : Plane) : weight ξ ≤ denom t ξ :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
theorem denom_base (t : ℝ) (ξ : Plane) : base t ≤ denom t ξ :=
  Real.sqrt_le_sqrt (add_le_add (one_le_pow₀ (weight_one ξ)) le_rfl)
theorem denom_pos (t : ℝ) (ξ : Plane) : 0 < denom t ξ :=
  (base_pos t).trans_le (denom_base t ξ)
theorem denom_sq (t : ℝ) (ξ : Plane) : denom t ξ ^ 2 = weight ξ ^ 2 + t^2 :=
  Real.sq_sqrt (by positivity)
theorem base_sq (t : ℝ) : base t ^ 2 = 1+t^2 := Real.sq_sqrt (by positivity)

theorem slice_joint (k : ℕ) (v : Contrast) :
    Measurable (fun p : Plane × ℝ => slice k v p.2 p.1) := by
  have h : Continuous (fun p : Plane × ℝ => denom p.2 p.1) := by
    unfold denom
    exact (((weight_continuous.comp continuous_fst).pow 2).add
      (continuous_snd.pow 2)).sqrt
  exact ((graph_meas k v).comp measurable_fst).div h.measurable

theorem slice_meas (k : ℕ) (v : Contrast) (t : ℝ) : Measurable (slice k v t) :=
  by
    have hp : Measurable (fun ξ : Plane => (ξ,t)) := measurable_id.prodMk measurable_const
    have hm := (slice_joint k v).comp hp
    simpa only [Function.comp_def] using! hm

theorem slice_nonneg (k : ℕ) (v : Contrast) (t : ℝ) (ξ : Plane) : 0 ≤ slice k v t ξ :=
  div_nonneg (graph_nonneg _ _ _) (denom_pos _ _).le

theorem slice_int {k : ℕ} {v : Contrast} {B : ℝ} (h : Square (graph k v) B) (t : ℝ) :
    Integrable (fun ξ => slice k v t ξ ^ 2) := by
  refine (h.transfer (slice_nonneg k v t) (slice_meas k v t) ?_).int
  filter_upwards with ξ
  exact div_le_self (h.nonneg ξ) ((weight_one ξ).trans (denom_weight t ξ))

theorem graph_zero (v : Contrast) : Square (graph 0 v) ‖v‖ := by
  unfold graph
  simpa only [pow_zero,one_mul] using freq_budget v

theorem weight_ratio {t : ℝ} (ht : t ≠ 0) (ξ : Plane) :
    weight ξ ^ 2 = 1+4*π*t^2*ratioHeat t ξ := by
  rw [weight,Real.sq_sqrt (by positivity),ratioHeat]
  field_simp
  ring

theorem decay {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u)^2 ≤ 1 ∧ u*Real.exp (-u)^2 ≤ 1 ∧
      (1-Real.exp (-u))^2 ≤ 1 ∧ (1-Real.exp (-u))^2 ≤ u := by
  have h := Real.exp_pos (-u)
  have h' : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  have hx := mul_le_of_le_one_right h.le h'
  have hy : u*Real.exp (-u) ≤ 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp u]
  refine ⟨by nlinarith,?_,by nlinarith,by nlinarith [Real.add_one_le_exp (-u)]⟩
  rw [sq]
  exact (mul_le_mul_of_nonneg_left hx hu).trans hy

theorem heat_low {t : ℝ} (ht : t ≠ 0) (ξ : Plane) :
    Real.exp (-ratioHeat t ξ)*denom t ξ ≤ 5*base t := by
  let u := ratioHeat t ξ
  have hu : 0 ≤ u := by unfold u ratioHeat;positivity
  obtain ⟨h₁,h₂,_,_⟩ := decay hu
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (base_pos t).le)
  rw [mul_pow,mul_pow,denom_sq,base_sq,weight_ratio ht]
  have h₃ : 4*π*(u*Real.exp (-u)^2) ≤ 16 :=
    (mul_le_of_le_one_right (by positivity) h₂).trans (by linarith [Real.pi_lt_four])
  change Real.exp (-u)^2 * (1+4*π*t^2*u+t^2) ≤ _
  nlinarith only [h₁,mul_le_mul_of_nonneg_right h₁ (sq_nonneg t),
    mul_le_mul_of_nonneg_right h₃ (sq_nonneg t),sq_nonneg t]

theorem heat_high {t : ℝ} (ht : t ≠ 0) (ξ : Plane) :
    (1-Real.exp (-ratioHeat t ξ))*denom t ξ ≤ 2*weight ξ := by
  let u := ratioHeat t ξ
  have hu : 0 ≤ u := by unfold u ratioHeat;positivity
  obtain ⟨_,_,h₁,h₂⟩ := decay hu
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (weightE_pos ξ).le)
  rw [mul_pow,mul_pow,denom_sq,mul_add]
  have hm : t^2*u ≤ weight ξ^2 := by
    rw [weight_ratio ht]
    change t^2*u ≤ 1+4*π*t^2*u
    nlinarith only [mul_le_mul_of_nonneg_right
      (show 1 ≤ 4*π by linarith [Real.pi_gt_three]) (mul_nonneg (sq_nonneg t) hu)]
  refine (add_le_add (mul_le_of_le_one_left (sq_nonneg (weight ξ)) h₁)
    ((mul_le_mul_of_nonneg_right h₂ (sq_nonneg t)).trans (show u*t^2 ≤ weight ξ^2 by rwa [mul_comm]))).trans ?_
  nlinarith [sq_nonneg (weight ξ)]

end Helmholtz.Simple.Upper.HalfOrder
end
