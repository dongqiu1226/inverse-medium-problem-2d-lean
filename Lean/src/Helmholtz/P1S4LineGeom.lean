import Helmholtz.P1S4Normalize

/-! Lemma 4.4, C. Straight rays and the one-leg separation
criterion for a flat metric. The separation threshold is independent
of the decay order. -/
noncomputable section
open Set Filter Topology MeasureTheory
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Phase
open scoped Real
namespace Helmholtz.P1S4Actual

variable {b : Symbol} {h t a ε : ℝ} {x y : Plane}

def line (a : ℝ) (x ξ : Plane) (s : ℝ) := (x + s • ((2/a) • ξ),ξ)

theorem line_trajectory (a : ℝ) (x ξ : Plane) :
    Trajectory (fun _ => a) (x,ξ) (line a x ξ) := by
  refine ⟨by simp [line],?_⟩
  intro s
  have h₁ := (hasDerivAt_const s x).add ((hasDerivAt_id' s).smul_const ((2/a) • ξ))
  have h₂ := hasDerivAt_const s ξ
  simpa [line,Hamilton,gradient] using! h₁.prodMk h₂

theorem distance_flat (hh : 0 < h) (x y : Plane) (t : ℝ) :
    distance x y (h*tau t) / h = |tau t| + ‖h⁻¹ • (x-y)‖ := by
  rw [distance,abs_mul,abs_of_pos hh,add_div,mul_div_cancel_left₀ _ hh.ne',
    norm_smul,Real.norm_of_nonneg (inv_pos.mpr hh).le,inv_mul_eq_div]

theorem weight_flat (hh : 0 < h) (x y : Plane) (t : ℝ) :
    weight h x y (h*tau t) ≤ (2*π)*size t (h⁻¹ • (x-y)) := by
  rw [weight,distance_flat hh,size,tau,abs_mul,abs_of_pos (by positivity : 0 < 2*π),
    Real.norm_eq_abs]
  have hp : 1 ≤ 2*π := by linarith [Real.pi_gt_three]
  linarith [le_mul_of_one_le_left (norm_nonneg (h⁻¹ • (x-y))) hp]

theorem Miss.flat_far (hs : Miss (fun _ => a) b ε x y (h*tau t)) (hh : 0 < h)
    (he : 0 < ε) (hL : 2 ≤ size t (h⁻¹ • (x-y))) :
    far b a ((ε/4)^2) x (h⁻¹ • (x-y)) t := by
  let z := h⁻¹ • (x-y)
  have hl := size_pos t z
  intro ξ hξ
  rw [gradient_scale,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hl).le]
  apply pow_le_pow_left₀ (by positivity)
  rw [le_inv_mul_iff₀ hl]
  have h₁ := hs ξ hξ _ (line_trajectory a x ξ)
  have h₂ := div_le_div_of_nonneg_right h₁ hh.le
  rw [mul_div_assoc,distance_flat hh] at h₂
  have h₃ : (line a x ξ (-(h*tau t))).1-y = h • (z - (2*π*t) • ((2/a) • ξ)) := by
    simp only [line,z,tau,neg_smul,smul_sub,smul_inv_smul₀ hh.ne']
    rw [smul_smul h]
    abel
  rw [h₃,norm_smul h,Real.norm_of_nonneg hh.le,mul_div_cancel_left₀ _ hh.ne'] at h₂
  have ht : ‖t‖ ≤ |tau t| := by
    rw [tau,abs_mul,abs_of_pos (by positivity : 0 < 2*π),Real.norm_eq_abs]
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])
  have h₄ : size t z ≤ 4*(|tau t|+‖z‖) := by
    change 2 ≤ size t z at hL
    unfold size at *
    linarith
  exact le_trans (by linarith [mul_le_mul_of_nonneg_left h₄ he.le] :
    size t z * (ε/4) ≤ ε*(|tau t|+‖z‖)) h₂

#print axioms line_trajectory
#print axioms distance_flat
#print axioms weight_flat
#print axioms Miss.flat_far
end Helmholtz.P1S4Actual
end
