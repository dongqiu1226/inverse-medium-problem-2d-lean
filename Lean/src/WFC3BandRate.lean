import WFC3BandNorm

/-! The h^(1/4) loss from the truncated H^(1/4) and negative norms
in Proposition 4.1. The constant is independent of the pair. -/
noncomputable section
open Helmholtz.Data
open scoped Real ContDiff
namespace Helmholtz.Instability.Strip.Band

theorem quarter_rate {h : ℝ} (hh : 0 < h) (hu : h ≤ 1) (A : ℝ) :
    h^(1/4:ℝ) * (1+(A/h)^2)^(1/8:ℝ) ≤ (1+A^2)^(1/8:ℝ) := by
  have he : h^(1/4:ℝ) = (h^2)^(1/8:ℝ) := by
    rw [← Real.rpow_natCast_mul hh.le]
    norm_num
  rw [he,←Real.mul_rpow (by positivity) (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
  rw [show h^2 * (1+(A/h)^2) = h^2+A^2 by field_simp <;> ring]
  nlinarith

theorem quarter_error {p m : Medium} (hp : ContDiff ℝ ∞ p.n) (hm : ContDiff ℝ ∞ m.n)
    {h : ℝ} (hh : 0 < h) (hu : h ≤ 1) (A : ℝ) :
    Real.sqrt h * (normAt p m (trunc (A/h)) + normAt p m negative) ≤
      ((1+A^2)^(1/8:ℝ)+1) * h^(1/4:ℝ) * energyError p m := by
  have he : Real.sqrt h = h^(1/4:ℝ) * h^(1/4:ℝ) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_add hh]
    norm_num
  have hn : 0 ≤ energyError p m := norm_nonneg _
  have hu' : h^(1/4:ℝ) ≤ 1 := Real.rpow_le_one hh.le hu (by norm_num)
  rw [he,mul_assoc]
  refine le_trans (b:= h^(1/4:ℝ) * (((1+A^2)^(1/8:ℝ)+1)*energyError p m))
    (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by exact le_of_eq (by ring))
  rw [mul_add,add_mul,one_mul]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_left (trunc_bound hp hm (A/h)) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (quarter_rate hh hu A) hn
  · exact (mul_le_mul_of_nonneg_left (negative_bound hp hm) (by positivity)).trans
      (mul_le_of_le_one_left hn hu')

#print axioms quarter_rate
#print axioms quarter_error
end Helmholtz.Instability.Strip.Band
end
