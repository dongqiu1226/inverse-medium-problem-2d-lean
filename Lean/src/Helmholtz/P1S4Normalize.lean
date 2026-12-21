import Helmholtz.P1S4Gain

/-! Lemma 4.4, C. Restore the time convention 2πt when
comparing the moving physical scale with the Schur weight. -/
noncomputable section
open Set Filter Topology MeasureTheory
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1ShortJoin Helmholtz.P1S4Short
open scoped Real
namespace Helmholtz.P1S4Actual

variable {h : ℝ}

theorem tau_neg (t : ℝ) : tau (-t) = -tau t := by unfold tau; ring

theorem weight_neg (h : ℝ) (x y : Plane) (t : ℝ) :
    weight h x y (-t) = weight h x y t := by simp [weight,distance]

theorem tau_weight (hh : 0 < h) (x y : Plane) (t : ℝ) :
    1+‖t‖+‖h⁻¹ • (x-y)‖ ≤ weight h x y (h*tau t) := by
  have ht : ‖t‖ ≤ |tau t| := by
    rw [tau,abs_mul,abs_of_pos (by positivity : 0 < 2*π),Real.norm_eq_abs]
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])
  rw [weight,distance,abs_mul,abs_of_pos hh,add_div,mul_div_cancel_left₀ _ hh.ne',
    norm_smul,Real.norm_of_nonneg (inv_pos.mpr hh).le,inv_mul_eq_div,add_assoc]
  exact add_le_add_right (add_le_add_left ht _) _

theorem restore {u : ℂ} {C : ℝ} {N : ℕ} {x y : Plane} {t : ℝ}
    (hh : 0 < h) (h₁ : weight h x y (h*tau t)^N * ‖u‖ ≤ C) :
    ‖u‖ ≤ C * (1+‖t‖+‖h⁻¹ • (x-y)‖)^(-(N:ℝ)) := by
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast,← div_eq_mul_inv,
    le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (tau_weight hh x y t) N) (norm_nonneg _)).trans h₁

#print axioms tau_neg
#print axioms weight_neg
#print axioms tau_weight
#print axioms restore
end Helmholtz.P1S4Actual
end
