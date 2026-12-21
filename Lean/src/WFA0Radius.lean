import Helmholtz.MainStability

/-! Theorem 1.1. A uniform comparison constant for near-field data
can be absorbed without changing the radius or moving the penalty into Q. -/
noncomputable section
open Set Helmholtz.Data Helmholtz.Nontrapping Helmholtz.Main Helmholtz2D.Radius
namespace Helmholtz.WFA0

theorem scale_radius {A K δ : ℝ} (ha : 1 ≤ A) (hk : 0 < K) (hd : 0 < δ) :
    radius K δ ≤ A * radius K (A*δ) := by
  have hp := zero_lt_one.trans_le ha
  have had : δ ≤ A*δ := le_mul_of_one_le_left hd.le ha
  have h₁ := budget_one (mul_pos hp hd)
  have h₂ : logBudget (A*δ) ≤ logBudget δ :=
    Real.log_le_log (by positivity) (add_le_add_right (one_div_le_one_div_of_le hd had) _)
  have h₃ : logBudget δ ≤ A * logBudget (A*δ) := by
    have hu : Real.exp 1 + 1/δ ≤ A * (Real.exp 1 + 1/(A*δ)) := by
      rw [mul_add,show A * (1/(A*δ)) = 1/δ by field_simp]
      exact add_le_add_left (le_mul_of_one_le_left (Real.exp_pos _).le ha) _
    have hv := Real.log_le_log (by positivity) hu
    rw [Real.log_mul hp.ne' (by positivity)] at hv
    change logBudget δ ≤ Real.log A + logBudget (A*δ) at hv
    nlinarith [Real.log_le_sub_one_of_pos hp]
  have h₄ : denom K (logBudget (A*δ)) ≤ denom K (logBudget δ) := by
    have hl := zero_lt_one.trans_le h₁
    exact Real.log_le_log (by positivity)
      (add_le_add_right (div_le_div_of_nonneg_right h₂ hk.le) _)
  have h₅ := zero_lt_one.trans_le (denom_one hk (zero_le_one.trans h₁))
  rw [radius,radius,mul_add,← mul_div_assoc]
  exact add_le_add (le_mul_of_one_le_left hk.le ha)
    (div_le_div₀ (mul_nonneg hp.le (zero_le_one.trans h₁)) h₃ h₅ h₄)

theorem scale_rate {A K δ D r s : ℝ} (ha : 1 ≤ A) (hk : 0 < K)
    (hd : 0 < δ) (hD : 0 < D) (hs : 0 ≤ s) :
    (A*D)^r + radius K (A*δ)^(-s) ≤
      max (A^r) (A^s) * (D^r + radius K δ^(-s)) := by
  have hp := zero_lt_one.trans_le ha
  have hq := hk.trans_le (radius_ge hk hd)
  have hq' := hk.trans_le (radius_ge hk (mul_pos hp hd))
  rw [Real.mul_rpow hp.le hD.le,mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hx := Real.rpow_le_rpow hq.le (scale_radius ha hk hd) hs
  rw [Real.mul_rpow hp.le hq'.le] at hx
  rw [Real.rpow_neg hq'.le,Real.rpow_neg hq.le,← div_eq_mul_inv,← one_div]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa using hx)

#print axioms scale_radius
#print axioms scale_rate
end Helmholtz.WFA0
end

