import Helmholtz.P1S4Weight
import Helmholtz.P1S4Modulation
import Helmholtz.P1S4ModeBound
import Helmholtz.P1Short

/-! Lemmas 4.2 and 4.4, C. First moment of the squared
resolvent weight in two dimensions. This yields a quantitative
half-order modulus for evaluation on an uncut input. -/
noncomputable section
open Set Filter Topology MeasureTheory FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Mode
open Helmholtz.P1Short
open scoped Real ComplexConjugate
namespace Helmholtz.P1S4Resolvent

variable {h C : ℝ}

def halfWeight (C : ℝ) (ξ : Plane) := ‖ξ‖ * ‖weight C 1 ξ‖^2

theorem half_integrable (hc : 0 < C) : Integrable (halfWeight C) := by
  let a := min C ((2*π)^2)
  have ha : 0 < a := by unfold a; positivity
  refine (space_integrable.const_mul ((2/a)^2)).mono'
    (continuous_norm.mul ((weight_cont 1 hc).norm.pow 2)).aestronglyMeasurable ?_
  filter_upwards with ξ
  have hp : 0 < C + energy 1 ξ := by unfold energy; positivity
  have he : a*(1+‖ξ‖^2) ≤ C + energy 1 ξ := by
    rw [mul_add,mul_one,energy,mul_one]
    exact add_le_add (min_le_left _ _)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  have h₁ : ‖weight C 1 ξ‖ ≤ (2/a) * ((1+‖ξ‖)^2)⁻¹ := by
    rw [weight,Complex.norm_real,symbol,Real.norm_of_nonneg (by positivity),
      ← div_eq_mul_inv,le_div_iff₀ (by positivity),inv_mul_le_iff₀ hp,← mul_div_assoc,
      le_div_iff₀ ha]
    have h₂ : (1+‖ξ‖)^2 ≤ 2*(1+‖ξ‖^2) := by nlinarith [sq_nonneg (1-‖ξ‖)]
    linarith [mul_le_mul_of_nonneg_right h₂ ha.le]
  rw [halfWeight,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul (le_add_of_nonneg_left zero_le_one)
    (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) (sq_nonneg _) (by positivity)).trans_eq ?_
  rw [weightZ,Real.rpow_neg (by positivity),Real.rpow_ofNat]
  have hpos : 0 < 1+‖ξ‖ := by positivity
  field_simp

theorem difference_amp (hh : 0 < h) {x y : Plane} {r : ℝ}
    (hx : dist x y ≤ h*r^2) (ξ : Plane) :
    ‖amplitude (weight C h) x ξ - amplitude (weight C h) y ξ‖^2 ≤
      (4*π*r^2)*halfWeight C (h • ξ) := by
  have h₁ := P1S4Rows.mode_lip x y ξ
  have h₂ := norm_sub_le (mode x ξ) (mode y ξ)
  rw [mode_norm,mode_norm] at h₂
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hx (by positivity)) (norm_nonneg _))
  rw [amplitude,amplitude,← map_sub,RCLike.norm_conj,← sub_mul,norm_mul,mul_pow,scale]
  have h₄ := mul_le_mul h₂ h₃ (norm_nonneg _) (by positivity)
  rw [← sq] at h₄
  refine (mul_le_mul_of_nonneg_right h₄ (sq_nonneg _)).trans_eq ?_
  rw [halfWeight,norm_smul,Real.norm_of_nonneg hh.le]
  ring

#print axioms half_integrable
#print axioms difference_amp
end Helmholtz.P1S4Resolvent
end
