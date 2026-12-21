import NextB2Riesz

/-! Identification of the commutator with the principal part of
the physical normal operator after the multiplier cutoff. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data MeasureTheory Filter FourierTransform
open Helmholtz.P1S5Riesz (phase)
open Helmholtz.P1S5Symbol (Symbol)
open scoped Real
set_option maxHeartbeats 2100000

variable {p q : SpectrumE} {D : ℝ}

def principal (p q : SpectrumE) (x : Plane) : ℂ :=
  p x * potential q x * ((2*π:ℝ):ℂ)⁻¹

theorem principal_int (hp : Symbol p D) (hq : Integrable q) (hm : Measurable q) :
    Integrable (principal p q) := by
  obtain ⟨A,ha⟩ := hp.2.1.exists_bound_of_continuous hp.1.continuous
  have h := direct_int hp.integrable hq hp.1.continuous.measurable hm ha 0
  refine (h.integral_prod_left.mul_const ((2*π:ℝ):ℂ)⁻¹).congr ?_
  filter_upwards with x
  change (∫ y, direct p q 0 (x,y) * ((‖x-y‖⁻¹:ℝ):ℂ)) * ((2*π:ℝ):ℂ)⁻¹ = _
  rw [principal,potential,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  simp [direct,phase,mul_assoc]

theorem principal_hat (hp : Symbol p D) (hd : 0 ≤ D) (hq : Integrable q)
    (hm : Measurable q) (ξ : Plane) :
    𝓕 (principal p q) ξ = ∫ z, 𝓕 p (ξ-z) * (𝓕 q z / modulusE z) := by
  calc
    _ = 𝓕 (fun x => p x * potential q x) ξ * ((2*π:ℝ):ℂ)⁻¹ := by
      rw [Real.fourier_eq',Real.fourier_eq',← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with x
      change phase x ξ * principal p q x = phase x ξ * (p x*potential q x) * _
      unfold principal
      ring
    _ = _ := by
      rw [riesz_bilinear hp hd hq hm,← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with z
      rw [modulusE,div_eq_mul_inv,Complex.ofReal_mul (2*π) ‖z‖,
        mul_inv_rev,Complex.ofReal_inv]
      ring

theorem ordinary_hat (hp : Symbol p D) (hd : 0 ≤ D) (hq : Integrable q) (ξ : Plane) :
    𝓕 (fun x => q x * p x) ξ = ∫ z, 𝓕 p (ξ-z) * 𝓕 q z := by
  have h := Helmholtz.P1Fourier.physical_product hq (hp.hat_int hd)
  rw [hp.1.continuous.fourierInv_fourier_eq hp.integrable (hp.hat_int hd)] at h
  rw [h,Helmholtz.P1Tail.conv,← integral_sub_left_eq_self
    (fun z => 𝓕 p z * 𝓕 q (ξ-z)) volume ξ]
  simp only [sub_sub_cancel]

theorem bracket_eq (hp : Symbol p D) (hd : 0 ≤ D) (hq : Integrable q)
    (hm : Measurable q) (ξ : Plane) :
    bracket p (𝓕 q) ξ = 𝓕 (fun x => q x*p x) ξ - modulusE ξ * 𝓕 (principal p q) ξ := by
  have h : Integrable (fun z => 𝓕 p (ξ-z) * (𝓕 q z / modulusE z)) := by
    refine ((spectral_int hp hd hq ξ).mul_const ((2*π:ℝ):ℂ)⁻¹).congr ?_
    filter_upwards with z
    rw [modulusE,div_eq_mul_inv,Complex.ofReal_mul (2*π) ‖z‖,
      mul_inv_rev,Complex.ofReal_inv]
    ring
  rw [ordinary_hat hp hd hq,principal_hat hp hd hq hm,← integral_const_mul,
    ← integral_sub (ordinary_int hp hd hq ξ) (h.const_mul _)]
  rfl

theorem direction_le (j : Fin 2) (ξ : Plane) : ‖dSymbolE j ξ‖ ≤ ‖modulusE ξ‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [squared_modulusE]
  fin_cases j
  · exact le_add_of_nonneg_right (sq_nonneg _)
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem residual_le (F G : SpectrumE) (j : Fin 2) (ξ : Plane) (hz : ξ ≠ 0) :
    ‖(dSymbolE j*primitiveErrorE F G) ξ‖ ≤ ‖F ξ-modulusE ξ*G ξ‖ := by
  have hn := norm_pos_iff.mpr hz
  have hm : modulusE ξ ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity : 2*π*‖ξ‖ ≠ 0)
  have he : F ξ-modulusE ξ*G ξ = modulusE ξ*primitiveErrorE F G ξ := by
    rw [primitiveErrorE,mul_sub,mul_div_cancel₀ _ hm]
  rw [he,Pi.mul_apply,norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (direction_le _ _) (norm_nonneg _)

theorem positive_transfer {F G : SpectrumE} {C : ℝ} (h : MassE G positiveE C)
    (hm : Measurable F) (hle : ∀ᵐ ξ ∂volume, ‖F ξ‖ ≤ ‖G ξ‖) : MassE F positiveE C := by
  refine (positive_iff hm).mp (((positive_iff h.meas).mpr h).transfer
    (fun _ => by unfold rootMass;positivity)
    (Helmholtz.Interfaces.RayCompactness.weight_continuous.measurable.sqrt.mul hm.norm) ?_)
  filter_upwards [hle] with ξ hx
  exact mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _)

theorem residual_meas {F G : SpectrumE} (hf : Measurable F) (hg : Measurable G)
    (j : Fin 2) : Measurable (dSymbolE j*primitiveErrorE F G) := by
  have hd : Continuous (dSymbolE j) := by unfold dSymbolE;fun_prop
  have hm : Continuous modulusE := by unfold modulusE;fun_prop
  exact hd.measurable.mul ((hf.div hm.measurable).sub hg)

theorem principal_gain {C : ℝ} (hp : Symbol p D) (hd : 0 ≤ D) (hq : Integrable q)
    (hm : Measurable q) {F : SpectrumE} (hf : Measurable F)
    (he : F = 𝓕 (fun x => q x*p x)) (h : MassE (bracket p (𝓕 q)) positiveE C)
    (j : Fin 2) :
    MassE (dSymbolE j*primitiveErrorE F (𝓕 (principal p q))) positiveE C := by
  refine positive_transfer h
    (residual_meas hf (hat_cont (principal_int hp hq hm)).measurable j) ?_
  filter_upwards [P1S5Riesz.off_point 0] with ξ hx
  rw [bracket_eq hp hd hq hm,← he]
  exact residual_le _ _ j ξ hx

end Helmholtz.Simple.Upper.HalfOrder
end
