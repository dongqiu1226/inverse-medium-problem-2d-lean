import NextB2Principal
import NextB2Interpolate

/-! Compact multipliers on positive order 3/2. This allows us to
use the very same localized remainder as in the compactness proof.
There is no extension by zero of a differentiated distribution. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Kernel Helmholtz.P1S5Polar
open Helmholtz.P1S5Symbol (Symbol)
open MeasureTheory Filter FourierTransform
set_option maxHeartbeats 1900000

variable {A : P1S5Kernel.Matrix} {C R B D : ℝ} {v : Contrast} {p f F : SpectrumE}

def three (F : SpectrumE) (ξ : Plane) := root ξ ^ 3 * ‖F ξ‖

theorem three_meas (hf : Measurable F) : Measurable (three F) :=
  (weight_continuous.measurable.sqrt.pow_const 3).mul hf.norm

theorem three_nonneg (F : SpectrumE) (ξ : Plane) : 0 ≤ three F ξ :=
  mul_nonneg (pow_nonneg (root_pos _).le _) (norm_nonneg _)

theorem three_sq (v : Contrast) (ξ : Plane) :
    (three (freq v) ξ)^2 = gram 2 v ξ := by
  have hw := weightE_pos ξ
  rw [three,mul_pow,← pow_mul,mul_comm (3:ℕ) 2,pow_mul,root_sq,gram,graph]
  field_simp <;> ring

theorem strong_three (ha : Regular C R A) (he : Estimates C (Function.uncurry A))
    (hv : Integrable (⇑v) volume) :
    Square (three (𝓕 (liftR (ha.bound.act v)))) (23*M (cover C R)*negativeHalf v) := by
  let u := ha.bound.act v
  have hi := ha.bound.l1 hv
  obtain ⟨hint,hb⟩ := schur_three_halves ha he hv
  have heq : (fun ξ => three (𝓕 (liftR u)) ξ^2) =ᵐ[volume] gram 2 u := by
    filter_upwards [lift_fourier hi] with ξ hx
    change freq u ξ = _ at hx
    change (root ξ^3 * ‖𝓕 (liftR u) ξ‖)^2 = _
    rw [← hx]
    exact three_sq _ _
  refine ⟨three_nonneg _,three_meas (hat_cont (lift_integrable hi)).measurable,
    hint.congr heq.symm,mul_nonneg (mul_nonneg (by norm_num) ha.bound.mass.le)
      (Real.sqrt_nonneg _),?_⟩
  exact (integral_congr_ae heq).trans_le hb

theorem triple_bound (hp : Symbol p D) (hd : 0 ≤ D) (x z : Plane) :
    root x ^ 3 * ‖𝓕 p (x-z)‖ ≤ κ * (kernel D (x-z)*root z^3) := by
  have hr := reach_pos (x-z)
  have hk := κ_pos
  have hz := root_pos z
  calc
    _ ≤ (κ*Real.sqrt (reach (x-z))*root z)^3 * ‖𝓕 p (x-z)‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (root_pos x).le (root_shift x z) _)
        (norm_nonneg _)
    _ = (κ^3*root z^3)*(Real.sqrt (reach (x-z))*reach (x-z)*‖𝓕 p (x-z)‖) := by
      rw [mul_pow,mul_pow,pow_succ (Real.sqrt _) 2,Real.sq_sqrt hr.le]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (shift_bound hp hd _) (by positivity :
      0 ≤ κ^3*root z^3)).trans_eq (by unfold kernel;ring)

theorem three_product (hp : Symbol p D) (hd : 0 ≤ D) (hf : Integrable f)
    (h : Square (three (𝓕 f)) B) :
    Square (three (𝓕 (fun x => f x*p x))) (κ*((1+cost D)*B)) := by
  have hk := (kernel_bounds hd).1
  have hm : Measurable (𝓕 (fun x => f x*p x)) := by
    obtain ⟨L,hl⟩ := hp.2.1.exists_bound_of_continuous hp.1.continuous
    refine (hat_cont ((hf.norm.mul_const L).mono'
      (hf.aestronglyMeasurable.mul hp.1.continuous.aestronglyMeasurable) ?_)).measurable
    filter_upwards with x
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_left (hl x) (norm_nonneg _)
  refine ((hk.average h).scale κ_pos.le).transfer (three_nonneg _) (three_meas hm) ?_
  filter_upwards [average_exists hk h] with x hx
  rw [average_swap,← integral_const_mul,three,ordinary_hat hp hd hf]
  rw [← Real.norm_of_nonneg (pow_nonneg (root_pos x).le 3),← norm_smul,← integral_smul]
  refine norm_integral_le_of_norm_le (hx.const_mul κ) ?_
  filter_upwards with z
  rw [norm_smul,Real.norm_of_nonneg (pow_nonneg (root_pos x).le 3),norm_mul,
    ← mul_assoc,three]
  exact (mul_le_mul_of_nonneg_right (triple_bound hp hd _ _) (norm_nonneg _)).trans_eq
    (by ring)

theorem three_direction (hf : Measurable F) (h : Square (three F) B) (j : Fin 2) :
    MassE (dSymbolE j*F) positiveE B := by
  have hm : Measurable (dSymbolE j) := by unfold dSymbolE;fun_prop
  apply (positive_iff (hm.mul hf)).mp
  refine h.transfer (fun _ => by unfold rootMass;positivity)
    (weight_continuous.measurable.sqrt.mul (hm.mul hf).norm) ?_
  filter_upwards with ξ
  change root ξ * ‖dSymbolE j ξ*F ξ‖ ≤ root ξ^3 * ‖F ξ‖
  rw [norm_mul,← mul_assoc,pow_succ' (root ξ) 2,root_sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((direction_le j ξ).trans (modulusE_bound ξ)) (root_pos _).le) (norm_nonneg _)

end Helmholtz.Simple.Upper.HalfOrder
end
