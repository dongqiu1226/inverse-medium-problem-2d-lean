import Helmholtz.P1S4Excludes

/-! Lemma 4.4, C. Moving the input point of a missing ray.
Nearby points preserve the miss, and remote points pay the
entire decay weight in the input displacement. -/
noncomputable section
open Set Filter Topology Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
namespace Helmholtz.P1S4Actual

variable {m : Plane → ℝ} {b : Symbol} {x y z : Plane} {ε t h : ℝ}

def weight (h : ℝ) (x y : Plane) (t : ℝ) := 1 + distance x y t / h

theorem distance_nonneg (x y : Plane) (t : ℝ) : 0 ≤ distance x y t :=
  add_nonneg (abs_nonneg _) (norm_nonneg _)

theorem weight_pos (hh : 0 < h) (x y : Plane) (t : ℝ) : 0 < weight h x y t :=
  add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (distance_nonneg _ _ _) hh.le)

theorem distance_triangle (x y z : Plane) (t : ℝ) :
    distance x z t ≤ distance x y t + ‖z-y‖ := by
  unfold distance
  rw [norm_sub_rev z y,add_assoc]
  exact add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _

def fraction (ε : ℝ) := min (1/2:ℝ) (ε/2)

theorem fraction_pos (he : 0 < ε) : 0 < fraction ε := by unfold fraction; positivity

theorem Miss.move (hs : Miss m b ε x y t) (he : 0 < ε)
    (hz : ‖z-y‖ ≤ fraction ε * distance x y t) :
    Miss m b (ε/4) x z t ∧ distance x y t ≤ 2*distance x z t := by
  have hp := distance_nonneg x y t
  have h₁ := hz.trans (mul_le_mul_of_nonneg_right (show fraction ε ≤ 1/2 from min_le_left _ _) hp)
  have h₂ := hz.trans (mul_le_mul_of_nonneg_right (show fraction ε ≤ ε/2 from min_le_right _ _) hp)
  have h₃ : distance x z t ≤ 2*distance x y t := by linarith [distance_triangle x y z t]
  have h₄ := distance_triangle x z y t
  rw [norm_sub_rev y z] at h₄
  refine ⟨?_,by linarith⟩
  intro ξ hξ w hw
  have h₅ := hs ξ hξ w hw
  have h₆ := norm_sub_le_norm_sub_add_norm_sub (w (-t)).1 z y
  linarith [mul_le_mul_of_nonneg_left h₃ he.le]

theorem moving_weight (hh : 0 < h) (hz : distance x y t ≤ 2*distance x z t) :
    weight h x y t ≤ 2*weight h x z t := by
  unfold weight
  have h₁ := div_le_div_of_nonneg_right hz hh.le
  rw [mul_div_assoc] at h₁
  linarith

theorem remote_weight (hh : 0 < h) (he : 0 < ε)
    (hz : fraction ε * distance x y t ≤ ‖z-y‖) :
    weight h x y t ≤ (fraction ε)⁻¹ * (1 + ‖h⁻¹ • (z-y)‖) := by
  have h₁ := div_le_div_of_nonneg_right hz hh.le
  rw [mul_div_assoc] at h₁
  rw [weight,le_inv_mul_iff₀ (fraction_pos he),norm_smul,Real.norm_of_nonneg
    (inv_pos.mpr hh).le,inv_mul_eq_div]
  linarith [show fraction ε ≤ 1/2 from min_le_left _ _]

#print axioms distance_nonneg
#print axioms weight_pos
#print axioms distance_triangle
#print axioms fraction_pos
#print axioms Miss.move
#print axioms moving_weight
#print axioms remote_weight
end Helmholtz.P1S4Actual
end
