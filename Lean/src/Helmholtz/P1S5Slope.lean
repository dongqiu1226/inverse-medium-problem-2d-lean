import Helmholtz.P1S5WeakTest
import Helmholtz.P1S5HOne

/-!
Class C. Lemma 5.5, source/main.tex 1672–1678.
Return from the third radial moment in Riesz coordinates to H¹ in
physical coordinates. Difference quotients are in the original
real L² space.
-/
noncomputable section
namespace Helmholtz.P1S5Gain
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Kernel MeasureTheory Filter Real
set_option maxHeartbeats 1300000

variable {w : Contrast} {U : State}

theorem spectral_power (hu : Spectral w U) (hi : Integrable (power 3 U)) :
    Integrable (power 2 (freq w)) := by
  apply hi.congr
  filter_upwards [hu.energy_ae] with ξ hx
  have hp : ∀ z : State, power 3 z ξ = ‖ξ‖^3 * mass z ξ := fun _ => rfl
  rw [hp,hx,riesz,power]
  by_cases h : ξ = 0
  · simp [h]
  have he := (norm_ne_zero_iff.mpr h)
  field_simp

theorem hOne_from_power (hi : Integrable (power 2 (freq w))) : InHOne w := by
  apply (((Lp.memLp (freq w)).norm.integrable_sq).add (hi.const_mul ((2*π)^2))).congr
  filter_upwards with ξ
  rw [Pi.add_apply,power,weight,sq_sqrt (by positivity)]
  ring

def slopeField (j : Fin 2) (t : ℝ) (w : Contrast) : Contrast := t⁻¹ • inc j t w

variable (j : Fin 2) {t : ℝ}

theorem slope_ae (w : Contrast) (t : ℝ) :
    ∀ᵐ x ∂volume, slopeField j t w x = t⁻¹*(w (x+t • direction j)-w x) := by
  filter_upwards [Lp.coeFn_smul t⁻¹ (inc j t w),Lp.coeFn_sub (shifted j t w) w,
    shifted_ae j t w] with x hx hy he
  rw [slopeField,hx,Pi.smul_apply,smul_eq_mul,inc,hy,Pi.sub_apply,he]

theorem slope_int (hw : Supported w) (t : ℝ) : Integrable (⇑(slopeField j t w)) volume := by
  have hu : Inside 1 w := hw
  apply (((hu.inc j t).integrable).const_mul t⁻¹).congr
  exact (Lp.coeFn_smul t⁻¹ (inc j t w)).symm

theorem slope_wave (hw : Supported w) (ht : 0 < t) :
    ∀ᵐ ξ ∂volume, ‖freq (slopeField j t w) ξ‖ ≤ 2*π*‖ξ‖*‖freq w ξ‖ := by
  filter_upwards [freq_inc j t (show Inside 1 w from hw),
    Lp.coeFn_smul t⁻¹ (freq (inc j t w))] with ξ hx hy
  rw [slopeField,freq_scale,hy,Pi.smul_apply,hx,norm_smul,norm_mul,
    ← wave_phase,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [← div_eq_inv_mul,div_le_iff₀ ht]
  refine (wave_growth _).trans ?_
  rw [abs_mul,abs_of_pos ht,mul_comm t,← mul_assoc]
  gcongr
  exact coordinate _ _

theorem slope_small (hw : Supported w) (h : Integrable (power 2 (freq w))) (ht : 0 < t) :
    ‖slopeField j t w‖ ≤ √((2*π)^2 * ∫ ξ, power 2 (freq w) ξ) := by
  have hp : 0 ≤ ∫ ξ, power 2 (freq w) ξ :=
    integral_nonneg (fun _ => mul_nonneg (by positivity) (sq_nonneg _))
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [← freq_norm,energy,sq_sqrt (by positivity),← integral_const_mul]
  refine integral_mono_ae (Lp.memLp _).norm.integrable_sq (h.const_mul _) ?_
  filter_upwards [slope_wave j hw ht] with ξ hx
  exact (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans_eq (by unfold power; ring)

#print axioms spectral_power
#print axioms hOne_from_power
#print axioms slope_ae
#print axioms slope_int
#print axioms slope_wave
#print axioms slope_small
end Helmholtz.P1S5Gain
end
