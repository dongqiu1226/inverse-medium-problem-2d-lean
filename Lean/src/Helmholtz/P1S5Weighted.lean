import Helmholtz.P1S5MultiplierSymbol
import Helmholtz.P1S5Young
import Helmholtz.P1RayTests
import Helmholtz.P1Fourier

/-!
Class C. Lemma 5.5, source/main.tex 1659–1663.
A weighted estimate on the true integral Fourier transform of the
product. Only integrability of the supported sample is used here.
-/
noncomputable section
namespace Helmholtz.P1S5Symbol
open Helmholtz.Data MeasureTheory FourierTransform Real Filter
open Helmholtz.Interfaces.RayCompactness
set_option maxHeartbeats 1300000

def ratio (y : Plane) := (1+2*π)*(1+‖y‖)

theorem transfer (x y : Plane) :
    √(weight (x-y)) ≤ ratio y * √(weight x) := by
  have hx := weight_one x
  have hp := norm_nonneg y
  have hπ := Real.pi_pos
  have hr : 1 ≤ ratio y := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right hp)
  have he : weight (x-y) ≤ 1+2*π*‖x-y‖ := by
    rw [weight, Real.sqrt_le_left (by positivity)]
    nlinarith [show 0 ≤ 2*π*‖x-y‖ by positivity]
  rw [Real.sqrt_le_left (mul_nonneg (by linarith) (Real.sqrt_nonneg _)),
    mul_pow,Real.sq_sqrt (by linarith)]
  refine he.trans ?_
  calc
    _ ≤ 1+2*π*(weight x+‖y‖) := by
      have h := (norm_sub_le x y).trans (add_le_add (weight_large x) (le_refl ‖y‖))
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity))
    _ ≤ ratio y * weight x := by
      unfold ratio
      have h := mul_le_mul_of_nonneg_left hx hp
      nlinarith [mul_le_mul_of_nonneg_left h hπ.le]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)

def majorant (D : ℝ) (x : Plane) := (1+2*π) * envelope D x

theorem majorant_int (D : ℝ) : Integrable (majorant D) :=
  (envelope_integrable D).const_mul _

theorem majorant_nonneg {D : ℝ} (hD : 0 ≤ D) (x : Plane) : 0 ≤ majorant D x := by
  unfold majorant envelope
  positivity

def density (g : Plane → ℂ) (x : Plane) := ‖𝓕 g x‖ / √(weight x)

theorem density_nonneg (g : Plane → ℂ) (x : Plane) : 0 ≤ density g x := by
  unfold density
  positivity

theorem density_cont {g : Plane → ℂ} (hg : Integrable g) : Continuous (density g) := by
  have hc : Continuous (𝓕 g) := VectorFourier.fourierIntegral_continuous
    (L := innerₗ Plane) Real.continuous_fourierChar continuous_inner hg
  exact hc.norm.div weight_continuous.sqrt (fun x =>
    (Real.sqrt_pos.mpr (zero_lt_one.trans_le (weight_one x))).ne')

theorem product_bound {g : Plane → ℂ} (hg : Integrable g) {D : ℝ} (hD : 0 ≤ D)
    (x : Plane) :
    Integrable (fun y => majorant D y * density g (x-y)) := by
  have hh := (density_cont hg).comp (continuous_const.sub continuous_id : Continuous (fun y => x-y))
  refine ((majorant_int D).mul_const (∫ z, ‖g z‖)).mono'
    ((majorant_int D).aestronglyMeasurable.mul hh.aestronglyMeasurable)
    (Eventually.of_forall ?_)
  intro y
  rw [Real.norm_of_nonneg (mul_nonneg (majorant_nonneg hD y) (density_nonneg _ _))]
  refine mul_le_mul_of_nonneg_left ?_ (majorant_nonneg hD y)
  exact (div_le_self (norm_nonneg _) (Real.one_le_sqrt.mpr (weight_one (x-y)))).trans
    (VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
      (innerₗ Plane) g (x-y))

theorem product_density {g a : Plane → ℂ} (hg : Integrable g) {D : ℝ} (hD : 0 ≤ D)
    (ha : Symbol a D) (x : Plane) :
    density (fun z => g z * a z) x ≤ ∫ y, majorant D y * density g (x-y) := by
  have he : 𝓕 (fun z => g z * a z) = Helmholtz.P1Tail.conv (𝓕 a) (𝓕 g) := by
    have h := Helmholtz.P1Fourier.physical_product hg (ha.hat_int hD)
    rw [ha.1.continuous.fourierInv_fourier_eq ha.integrable (ha.hat_int hD)] at h
    exact h
  rw [density,he,Helmholtz.P1Tail.conv]
  have hx := Real.sqrt_pos.mpr (zero_lt_one.trans_le (weight_one x))
  refine (div_le_div_of_nonneg_right (norm_integral_le_integral_norm _) hx.le).trans ?_
  rw [← integral_div]
  refine integral_mono_of_nonneg (Eventually.of_forall fun y =>
    div_nonneg (norm_nonneg _) hx.le) (product_bound hg hD x) (Eventually.of_forall ?_)
  intro y
  dsimp only
  rw [norm_mul,density,← mul_div_assoc]
  have hy := Real.sqrt_pos.mpr (zero_lt_one.trans_le (weight_one (x-y)))
  rw [div_le_div_iff₀ hx hy]
  have hb : ‖𝓕 a y‖ * ratio y ≤ majorant D y := by
    rw [ratio,majorant,mul_comm ‖𝓕 a y‖,mul_assoc]
    exact mul_le_mul_of_nonneg_left (ha.first_moment hD y) (by positivity)
  exact (mul_le_mul_of_nonneg_left (transfer x y) (by positivity :
    0 ≤ ‖𝓕 a y‖*‖𝓕 g (x-y)‖)).trans (by
      linarith only [mul_le_mul_of_nonneg_right hb
        (show 0 ≤ ‖𝓕 g (x-y)‖*√(weight x) by positivity)])

#print axioms transfer
#print axioms majorant_int
#print axioms majorant_nonneg
#print axioms density_nonneg
#print axioms density_cont
#print axioms product_bound
#print axioms product_density
end Helmholtz.P1S5Symbol
end
