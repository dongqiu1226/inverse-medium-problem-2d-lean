import Helmholtz.P1S5Weighted

/-!
Class C. Lemma 5.5, source/main.tex 1659–1663.
Bound the inverse conformal multiplier on the original negative-half
norm. The only symbol input is an L¹ budget on the derivatives of an
ordinary extension of the fourth root of the squared slowness.
-/
noncomputable section
namespace Helmholtz.P1S5Symbol
open Helmholtz.Data MeasureTheory FourierTransform Real Filter
open Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness Helmholtz.P1RayFourier
set_option maxHeartbeats 1100000

def realLift (v : Contrast) := (Complex.ofRealCLM.compLp v : State)

theorem density_ae {v : Contrast} (hv : Supported v) :
    (fun x => ‖half v x‖) =ᵐ[volume] density (realLift v : Plane → ℂ) := by
  filter_upwards [half_ae v, integral_rep (realLift v)
    (unit_integrable (complex_supported hv))] with x h₁ h₂
  change freq v x = _ at h₂
  rw [h₁,divide,norm_smul,Real.norm_eq_abs,abs_of_nonneg
    (inv_nonneg.mpr (Real.sqrt_nonneg _)),h₂,density,div_eq_mul_inv,mul_comm]

theorem density_energy {v : Contrast} (hv : Supported v) :
    Integrable (fun x => (density (realLift v : Plane → ℂ) x)^2) ∧
    negativeHalf v ^ 2 = ∫ x, (density (realLift v : Plane → ℂ) x)^2 := by
  have he : (fun x => ‖half v x‖^2) =ᵐ[volume]
      (fun x => (density (realLift v : Plane → ℂ) x)^2) := by
    filter_upwards [density_ae hv] with x hx
    exact congrArg (fun t : ℝ => t^2) hx
  exact ⟨((Lp.memLp (half v)).norm.integrable_sq).congr he,
    by rw [← half_norm,energy,integral_congr_ae he]⟩

def cost (D : ℝ) := 1 + ∫ y, majorant D y

theorem cost_pos {D : ℝ} (hD : 0 ≤ D) : 0 < cost D :=
  add_pos_of_pos_of_nonneg one_pos (integral_nonneg (majorant_nonneg hD))

theorem half_product {v w : Contrast} (hv : Supported v) (hw : Supported w)
    {D : ℝ} (hD : 0 ≤ D) {a : Plane → ℂ} (ha : Symbol a D)
    (he : ∀ᵐ x ∂(volume : Measure Plane), (v x : ℂ) = (w x : ℂ)*a x) :
    negativeHalf v ≤ cost D * negativeHalf w := by
  have hh : (realLift v : Plane → ℂ) =ᵐ[volume] fun x => realLift w x * a x := by
    filter_upwards [he,Complex.ofRealCLM.coeFn_compLp v,
      Complex.ofRealCLM.coeFn_compLp w] with x hx hm hn
    unfold realLift
    rw [hm,hn]
    exact hx
  have hp (x : Plane) : density (realLift v : Plane → ℂ) x ≤
      density (realLift w : Plane → ℂ) x + ∫ y, majorant D y * density (realLift w : Plane → ℂ) (x-y) := by
    refine le_trans ?_ (le_add_of_nonneg_left (density_nonneg _ _))
    have hs := product_density (g := (realLift w : Plane → ℂ))
      (unit_integrable (complex_supported hw)) hD ha x
    unfold density at hs ⊢
    rw [Real.fourier_congr_ae hh]
    exact hs
  have ht := Helmholtz.P1S5Young.young (majorant_nonneg hD)
    (density_nonneg _) (density_nonneg _) (majorant_int D)
    (density_energy hv).1 (density_energy hw).1 hp
  rw [← (density_energy hv).2,← (density_energy hw).2,← mul_pow] at ht
  have hu : 0 ≤ cost D * negativeHalf w := mul_nonneg (cost_pos hD).le
    (by rw [← half_norm]; exact norm_nonneg _)
  exact le_of_sq_le_sq ht hu

def fourth (n : Medium) (x : Plane) := √(√(n.n x))

theorem inverse_multiplier {n : Medium} {v w : Contrast} (hv : Supported v)
    (hw : ∀ᵐ x ∂(volume : Measure Plane), w x = (fourth n x)⁻¹ * v x)
    {D : ℝ} (hD : 0 ≤ D) {a : Plane → ℂ} (ha : Symbol a D)
    (he : ∀ x, ‖x‖ < 1 → a x = (fourth n x : ℂ)) :
    negativeHalf v ≤ cost D * negativeHalf w := by
  have hws : Supported w := by
    filter_upwards [hv,hw] with x hx hy
    intro h
    rw [hy,hx h,mul_zero]
  refine half_product hv hws hD ha ?_
  filter_upwards [hv,hw] with x hx hy
  rcases lt_or_ge ‖x‖ 1 with h|h
  · have hp : 0 < fourth n x := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (n.pos _))
    rw [hy,he x h,← Complex.ofReal_mul,mul_comm ((fourth n x)⁻¹ * v x),
      mul_inv_cancel_left₀ hp.ne']
  rw [hy,hx h,mul_zero,Complex.ofReal_zero,zero_mul]

#print axioms density_ae
#print axioms density_energy
#print axioms cost_pos
#print axioms half_product
#print axioms inverse_multiplier
end Helmholtz.P1S5Symbol
end
