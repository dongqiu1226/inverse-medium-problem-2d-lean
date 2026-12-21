import CoRadialPowers

/-! Lemma 5.7 (1892–1904). On any (0,D) the error multiplied by k r
has mass at most D + 10. The proof splits twice, so the second
stationary-phase loss does not introduce a logarithmic loss. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal ComplexConjugate
namespace Helmholtz.Paper.Schur
open Helmholtz.Concentration

def budget (k D r : ℝ) :=
  2 * below k⁻¹ 0 r + (above k⁻¹ (-(5/4:ℝ)) r +
    (below (k^(-(1/3:ℝ))) (-(1/2:ℝ)) r + above (k^(-(1/3:ℝ))) (-(3/2:ℝ)) r)) +
    D * below D 0 r

variable {k D r : ℝ}

theorem budget_mass (hk : 0 < k) (hd : 0 < D) :
    Integrable (budget k D) ∧ (∫ r, budget k D r) = D+10 := by
  have hc : 0 < k^(-(1/3:ℝ)) := by positivity
  obtain ⟨i₁,m₁⟩ := below_mass (inv_pos.mpr hk) (show (-1:ℝ) < 0 by norm_num)
  obtain ⟨i₂,m₂⟩ := above_mass (inv_pos.mpr hk) (show -(5/4:ℝ) < -1 by norm_num)
  obtain ⟨i₃,m₃⟩ := below_mass hc (show (-1:ℝ) < -(1/2:ℝ) by norm_num)
  obtain ⟨i₄,m₄⟩ := above_mass hc (show -(3/2:ℝ) < -1 by norm_num)
  obtain ⟨i₅,m₅⟩ := below_mass hd (show (-1:ℝ) < 0 by norm_num)
  have ia := i₂.fun_add (i₃.fun_add i₄)
  have ib := (i₁.const_mul (2:ℝ)).fun_add ia
  refine ⟨ib.add (i₅.const_mul D),?_⟩
  unfold budget
  rw [integral_add ib (i₅.const_mul D),integral_add (i₁.const_mul (2:ℝ)) ia,
    integral_add i₂ (i₃.fun_add i₄),integral_add i₃ i₄,integral_const_mul,integral_const_mul,
    m₁,m₂,m₃,m₄,m₅]
  ring

theorem budget_nonneg (hk : 0 < k) (hd : 0 < D) (r : ℝ) : 0 ≤ budget k D r := by
  have hb : 0 < k^(-(1/3:ℝ)) := by positivity
  have hc := inv_pos.mpr hk
  exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (below_nonneg hc _))
    (add_nonneg (above_nonneg hc _) (add_nonneg (below_nonneg hb _) (above_nonneg hb _))))
    (mul_nonneg hd.le (below_nonneg hd _))

theorem budget_bounds (hk : 0 < k) (hd : 0 < D) (hr : r ∈ Ioo 0 D) :
    k * (r * err k r) ≤ budget k D r ∧ r * r⁻¹ ≤ budget k D r := by
  have h := hr.1
  have hb : 0 < k^(-(1/3:ℝ)) := by positivity
  have hc := inv_pos.mpr hk
  have h₁ := mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (below_nonneg (r:=r) hc 0)
  have h₂ := add_nonneg (above_nonneg (r:=r) hc (-(5/4:ℝ)))
    (add_nonneg (below_nonneg (r:=r) hb (-(1/2:ℝ))) (above_nonneg (r:=r) hb (-(3/2:ℝ))))
  have hn : D * below D 0 r = 1 := by
    rw [below,indicator_of_mem hr,Real.rpow_zero,zero_add,Real.rpow_one,one_div,
      mul_inv_cancel₀ hd.ne']
  unfold budget
  rw [hn,mul_inv_cancel₀ h.ne']
  constructor
  · rcases le_or_gt 1 (k*r) with hl|hl
    · exact (high_scaled hk h hl).trans
        (add_le_add (le_add_of_nonneg_left h₁) le_rfl)
    · exact (low_scaled hk h hl).trans
        ((le_add_of_nonneg_right h₂).trans (le_add_of_nonneg_right zero_le_one))
  · exact le_add_of_nonneg_left (add_nonneg h₁ h₂)

#print axioms budget_mass
#print axioms budget_nonneg
#print axioms budget_bounds
end Helmholtz.Paper.Schur
end
