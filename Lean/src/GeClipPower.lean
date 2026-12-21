import GeClipSize

/-!
Lemma 5.4, lines 1613–1617. Classification C.
All powers are real powers. No rounding of the Hölder index or
replacement of the class C^(4,1) by C^5 occurs.
-/

noncomputable section
namespace Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

def gradExponent (m : ℝ) := (m-1)/(m+1)
def splitPower (m A : ℝ) := (2*A^3)^((m+1)/2)
def gradCost (m A : ℝ) := A * (splitPower m A)^(gradExponent m)
def splitCost (m A L : ℝ) :=
  1 + 4*A + splitPower m A + 2*gradCost m A*A^2 + (L+2)*gradCost m A*A

variable {m A L D Y k : ℝ}

theorem grad_exponent_pos (hm : 5 ≤ m) : 0 < gradExponent m := by
  exact div_pos (by linarith) (by linarith)

theorem split_power_pos (m : ℝ) (ha : 0 < A) : 0 < splitPower m A :=
  Real.rpow_pos_of_pos (by positivity) _

theorem grad_cost_pos (m : ℝ) (ha : 0 < A) : 0 < gradCost m A :=
  mul_pos ha (Real.rpow_pos_of_pos (split_power_pos m ha) _)

theorem cost_bounds (hL : 0 ≤ L) (ha : 0 < A) (m : ℝ) :
    0 < splitCost m A L ∧ 4*A ≤ splitCost m A L ∧ splitPower m A ≤ splitCost m A L ∧
    2*gradCost m A*A^2 ≤ splitCost m A L ∧
    (L+2)*gradCost m A*A ≤ splitCost m A L := by
  have hp := split_power_pos m ha
  have hg := grad_cost_pos m ha
  have h₁ : 0 ≤ 2*gradCost m A*A^2 := by positivity
  have h₂ : 0 ≤ (L+2)*gradCost m A*A := by positivity
  unfold splitCost
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem phase_power (hm : 5 ≤ m) (ha : 0 < A) (hD : 0 < D) (hY : 0 < Y)
    (he : Y ≤ 2*A^3 * D^2 * Y^(gradExponent m)) :
    Y ≤ splitPower m A * D^(m+1) := by
  have hm₀ : 0 < m+1 := by linarith
  have hu : 2/(m+1) + gradExponent m = 1 := by
    unfold gradExponent
    field_simp
    ring
  have h₁ : Y^(2/(m+1)) ≤ 2*A^3 * D^2 := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hY (gradExponent m))
    rw [← Real.rpow_add hY,hu,Real.rpow_one]
    exact he
  have h₂ := Real.rpow_le_rpow (by positivity) h₁ (show 0 ≤ (m+1)/2 by linarith)
  rw [← Real.rpow_mul hY.le,
    show 2/(m+1) * ((m+1)/2) = 1 by field_simp,
    Real.rpow_one,Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_two D,← Real.rpow_mul hD.le,
    show 2*((m+1)/2) = m+1 by ring] at h₂
  exact h₂

theorem phase_gradient (hm : 5 ≤ m) (ha : 0 < A) (hD : 0 < D) (hY : 0 ≤ Y)
    (he : Y ≤ splitPower m A * D^(m+1)) :
    A * Y^(gradExponent m) ≤ gradCost m A * D^(m-1) := by
  have he₁ := Real.rpow_le_rpow hY he (grad_exponent_pos hm).le
  have hm₀ : 0 < m+1 := by linarith
  have h₁ : (m+1)*gradExponent m = m-1 := by unfold gradExponent; field_simp
  rw [Real.mul_rpow (split_power_pos m ha).le (by positivity),
    ← Real.rpow_mul hD.le,h₁] at he₁
  rw [gradCost,mul_assoc]
  exact mul_le_mul_of_nonneg_left he₁ ha.le

theorem rpow_split (m : ℝ) (hD : 0 < D) :
    D^(m-1) * D^2 = D^(m+1) ∧ D^(m-1) * D = D^m := by
  constructor
  · rw [← Real.rpow_two,← Real.rpow_add hD,show m-1+2 = m+1 by ring]
  · calc
      _ = D^(m-1) * D^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hD,sub_add_cancel]

#print axioms grad_exponent_pos
#print axioms split_power_pos
#print axioms grad_cost_pos
#print axioms cost_bounds
#print axioms phase_power
#print axioms phase_gradient
#print axioms rpow_split
end Helmholtz.Simple.PhaseLift.Single
end
