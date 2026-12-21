import Helmholtz.P1S4MaskConfig
import Helmholtz.P1S4LowFinal

/-! Lemma 4.7, C. Charge the insertion errors at the same
power as the box estimate. A factor of thirteen absorbs the
three substitutions and the original masked estimate. -/
noncomputable section
open Set Filter Topology MeasureTheory
open Helmholtz.Data Helmholtz.P1Path Helmholtz.P1S4Reference
open Helmholtz.P1S4Mask Helmholtz.P1S4RawProp Helmholtz.P1S4Mass
namespace Helmholtz.P1S4Actual

variable {Z B : Set Phase} {Ω : Set Plane} {Φ : Flow} {T R l d r ρ : ℝ}
variable {K : Config Z B Ω Φ T R l d r ρ} {h U G S Q V : ℝ}

theorem Compare.transfer (hc : Compare K h U G) (hu : 0 ≤ U) (hg : 0 ≤ G)
    (hgu : G ≤ U) (hq' : 0 ≤ Q) (_hv' : 0 ≤ V)
    {q v : Func} (hq : Mass q S U G Q) (hv : Mass v S U G V)
    (x : Plane) (t : Times) (A : ℂ) (ha : ‖A‖ ≤ U)
    (hmask : ‖K.value h x t A q v‖ ≤ U^5*G*Q*V) :
    ‖original K h x t A q v‖ ≤ 13*(U^5*G*Q*V) := by
  have h₁ := hc x t A q v hq.space hv.space
  have h₂ := mul_le_mul hq.physical hv.physical
    (integral_nonneg fun _ => norm_nonneg _) (by positivity : 0 ≤ U*Q)
  have h₃ : 3*(U+G)^2*G ≤ 3*(2*U)^2*G :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) _) (by norm_num)) hg
  have h₄ : 0 ≤ (∫ z, ‖q z‖)*(∫ y, ‖v y‖) :=
    mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
  have h₅ := h₁.trans (mul_le_mul ha (mul_le_mul h₃ h₂ h₄ (by positivity)) (by positivity) hu)
  exact (norm_le_norm_sub_add _ (K.value h x t A q v)).trans
    ((add_le_add h₅ hmask).trans_eq (by ring))

theorem power_transfer {A C : ℝ} {p j : ℕ} (hh : 0 < h) (hone : h ≤ 1)
    (hp : p ≤ j) (hC : 0 ≤ C) (ha : A ≤ C) :
    A*(h^p)⁻¹ ≤ C*(h^j)⁻¹ :=
  mul_le_mul ha (inv_anti₀ (by positivity) (pow_le_pow_of_le_one hh.le hone hp))
    (by positivity) hC

theorem error_transfer {A D : ℝ} (hh : 0 < h) (hone : h ≤ 1) (j k : ℕ)
    (ha : 0 ≤ A) (hd : 0 ≤ D) (he : D ≤ A) :
    D*h^k ≤ A*(h^j)⁻¹ := by
  exact (mul_le_of_le_one_right hd (pow_le_one₀ hh.le hone)).trans
    (he.trans (le_mul_of_one_le_right ha ((one_le_inv₀ (by positivity)).mpr
      (pow_le_one₀ hh.le hone))))

#print axioms Compare.transfer
#print axioms power_transfer
#print axioms error_transfer
end Helmholtz.P1S4Actual
end
