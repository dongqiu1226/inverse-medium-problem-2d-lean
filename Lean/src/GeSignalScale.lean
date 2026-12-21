import GeFieldSignal

/-!
Lemma 5.4, lines 1586 and 1600. Classification C.
Use the D = 1 instance of the transfer tail in Lemma 5.1. The
constant is uniform for 0 ≤ X ≤ X₀. No smallness of e(k) is needed.
-/

noncomputable section
namespace Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

def observationCost (L c B C F G X₀ : ℝ) :=
  Real.sqrt (4*((F + G*X₀)^2 + L^2*(2*B)^2 + C^2 + C^2)) / c

theorem observationCost_nonneg (L B C F G X₀ : ℝ) {c : ℝ} (hc : 0 < c) :
    0 ≤ observationCost L c B C F G X₀ :=
  div_nonneg (Real.sqrt_nonneg _) hc.le

variable {η k L c B C F G X X₀ T Q : ℝ}

theorem signal_error (hk : 0 < k) (hη : 0 ≤ η) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hX : 0 ≤ X) (hh : X ≤ X₀) :
    (F*η+G/k*X)^2 ≤ (F+G*X₀)^2*(η+k⁻¹)^2 := by
  have hx := hX.trans hh
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_eq_mul_inv]
  nlinarith only [mul_nonneg hF (inv_pos.mpr hk).le,mul_nonneg (mul_nonneg hG hx) hη,
    mul_le_mul_of_nonneg_left hh (mul_nonneg hG (inv_pos.mpr hk).le)]

theorem signal_inverse (a : ℝ) (hk : 0 < k) (hη : 0 ≤ η) :
    (a/k)^2 ≤ a^2*(η+k⁻¹)^2 := by
  rw [div_eq_mul_inv,mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_pos.mpr hk).le
    (le_add_of_nonneg_left hη) 2) (sq_nonneg _)

theorem signal_scale (hk : 0 < k) (hη : 0 ≤ η) (hc : 0 < c)
    (hF : 0 ≤ F) (hG : 0 ≤ G) (hX : 0 ≤ X) (hh : X ≤ X₀)
    (ht : T ≤ (F*η + G/k*X)^2)
    (hq : c^2*Q ≤ 4*(T + L^2*(2*B/k)^2 + (C/k)^2 + (C/k)^2)) :
    Q ≤ (observationCost L c B C F G X₀ * (η+k⁻¹))^2 := by
  have h₀ := ht.trans (signal_error hk hη hF hG hX hh)
  have h₁ := mul_le_mul_of_nonneg_left (signal_inverse (2*B) hk hη) (sq_nonneg L)
  have h₂ := signal_inverse C hk hη
  have h₃ := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add h₀ h₁) h₂) h₂) (by norm_num : (0:ℝ) ≤ 4)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hc)
  refine (hq.trans h₃).trans_eq ?_
  unfold observationCost
  rw [mul_pow (_ / c),div_pow,Real.sq_sqrt (by positivity)]
  field_simp

#print axioms observationCost_nonneg
#print axioms signal_error
#print axioms signal_inverse
#print axioms signal_scale
end Helmholtz.Simple.PhaseLift.Single
end
