import CoRadialProfile

/-! Lemma 5.7. The two stationary-phase losses have different dividing
radii. The factor of r in the polar Jacobian is essential. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal ComplexConjugate
namespace Helmholtz.Paper.Schur
open Helmholtz.Concentration

variable {k r : ℝ}

theorem power_div (hr : 0 < r) (a : ℝ) : r^a / r = r^(a-1) := by
  rw [Real.rpow_sub hr,Real.rpow_one]

theorem cubic_scale (hk : 0 < k) (hr : 0 < r) (a : ℝ) :
    (r*Real.sqrt (k*r))^a / r = r^(3*a/2-1) / (k^(-(1/3:ℝ)))^(3*a/2-1+1) := by
  rw [Real.mul_rpow hr.le (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,
    ← Real.rpow_mul (mul_pos hk hr).le,Real.mul_rpow hk.le hr.le,
    ← Real.rpow_mul hk.le,show -(1/3:ℝ)*(3*a/2-1+1) = -(1/2*a) by ring,
    Real.rpow_neg hk.le,div_inv_eq_mul]
  calc
    _ = r^(a+1/2*a) / r * k^(1/2*a) := by rw [Real.rpow_add hr]; ring
    _ = _ := by rw [power_div hr,show a+1/2*a-1 = 3*a/2-1 by ring]

theorem quarter_scale (hk : 0 < k) (hr : 0 < r) (hl : 1 ≤ k*r) :
    (k*r)^(-(1/4:ℝ)) / r = above (k⁻¹) (-(5/4:ℝ)) r := by
  have hmem : r ∈ Ici k⁻¹ := by
    rw [mem_Ici,inv_eq_one_div,div_le_iff₀ hk,mul_comm]
    exact hl
  rw [above,indicator_of_mem hmem,Real.mul_rpow hk.le hr.le,
    show -(5/4:ℝ)+1 = -(1/4:ℝ) by norm_num,Real.inv_rpow hk.le,div_inv_eq_mul,
    ← show -(1/4:ℝ)-1 = -(5/4:ℝ) by norm_num,← power_div hr]
  ring

theorem split_cubic (hk : 0 < k) (hr : 0 < r) :
    min ((r*Real.sqrt (k*r))^(1/3:ℝ)) ((r*Real.sqrt (k*r))^(-(1/3:ℝ))) / r ≤
      below (k^(-(1/3:ℝ))) (-(1/2:ℝ)) r + above (k^(-(1/3:ℝ))) (-(3/2:ℝ)) r := by
  rcases lt_or_ge r (k^(-(1/3:ℝ))) with h|h
  · refine (div_le_div_of_nonneg_right (min_le_left _ _) hr.le).trans ?_
    rw [below,indicator_of_mem (show r ∈ Ioo 0 (k^(-(1/3:ℝ))) from ⟨hr,h⟩),
      cubic_scale hk hr,show 3*(1/3:ℝ)/2-1 = -(1/2:ℝ) by norm_num]
    exact le_add_of_nonneg_right (above_nonneg (by positivity) _)
  · refine (div_le_div_of_nonneg_right (min_le_right _ _) hr.le).trans ?_
    rw [above,indicator_of_mem (show r ∈ Ici (k^(-(1/3:ℝ))) from h),
      cubic_scale hk hr,show 3*(-(1/3:ℝ))/2-1 = -(3/2:ℝ) by norm_num]
    exact le_add_of_nonneg_left (below_nonneg (by positivity) _)

theorem high_scaled (hk : 0 < k) (hr : 0 < r) (hl : 1 ≤ k*r) :
    k * (r * err k r) ≤ above k⁻¹ (-(5/4:ℝ)) r +
      (below (k^(-(1/3:ℝ))) (-(1/2:ℝ)) r + above (k^(-(1/3:ℝ))) (-(3/2:ℝ)) r) + 1 := by
  calc
    _ = loss (k*r) (r*Real.sqrt (k*r)) / r + 1 := by
      rw [err,if_pos hl]
      field_simp
      <;> ring
    _ ≤ _ := by
      rw [loss,add_div,quarter_scale hk hr hl]
      exact add_le_add (add_le_add le_rfl (split_cubic hk hr)) le_rfl

theorem low_scaled (hk : 0 < k) (hr : 0 < r) (hl : k*r < 1) :
    k * (r * err k r) ≤ 2 * below k⁻¹ 0 r := by
  have hmem : r ∈ Ioo 0 k⁻¹ := by
    refine ⟨hr,?_⟩
    rw [inv_eq_one_div,lt_div_iff₀ hk,mul_comm]
    exact hl
  rw [err,if_neg (not_le.mpr hl),below,indicator_of_mem hmem,Real.rpow_zero,
    zero_add,Real.rpow_one,one_div,inv_inv,mul_add r,mul_inv_cancel₀ hr.ne']
  nlinarith [mul_lt_mul_of_pos_left hl hk]

#print axioms power_div
#print axioms cubic_scale
#print axioms quarter_scale
#print axioms split_cubic
#print axioms high_scaled
#print axioms low_scaled
end Helmholtz.Paper.Schur
end
