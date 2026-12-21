import Helmholtz.P1Low
import Helmholtz.P1RayFourier

/-! Lemma 4.7, lines 1142–1149, C. The even cutoff may be any Schwartz
function of mass one at zero frequency. Match its Fourier representation
to the centered physical-space difference of the actual C¹,¹ representative.
The scale used here is r = h/ε in the Fourier convention of P1Low. -/
noncomputable section
open MeasureTheory Helmholtz.Nontrapping Helmholtz.P1Low Metric
open scoped FourierTransform SchwartzMap

namespace Helmholtz.P1Even

def moment (β : 𝓢(Plane,ℂ)) : ℝ := ∫ y, ‖y‖^2 * ‖𝓕 β y‖

theorem symmetric (β : 𝓢(Plane,ℂ)) (he : ∀ y, β (-y) = β y) (y : Plane) :
    𝓕 β (-y) = 𝓕 β y := by
  have he' : (fun x : Plane => β (-x)) = ⇑β := funext he
  rw [SchwartzMap.fourier_coe, ← Real.fourierInv_eq_fourier_neg,
    Real.fourierInv_eq_fourier_comp_neg, he']

theorem mass (β : 𝓢(Plane,ℂ)) (hb : β 0 = 1) : (∫ y, 𝓕 β y) = 1 := by
  have h := β.integrable.fourierInv_fourier_eq
    (show Integrable (𝓕 (β : Plane → ℂ)) from (𝓕 β).integrable)
    (show ContinuousAt (β : Plane → ℂ) 0 from β.continuous.continuousAt)
  rw [Real.fourierInv_eq, hb] at h
  simpa only [inner_zero_right,AddChar.map_zero_eq_one,one_smul,SchwartzMap.fourier_coe] using h

theorem centered {q : Plane → ℂ} (hq : Differentiable ℝ q) {M : ℝ} (hm : 0 ≤ M)
    (hd : ∀ x y, ‖fderiv ℝ q y - fderiv ℝ q x‖ ≤ M * ‖y-x‖) (x z : Plane) :
    ‖q (z+x) + q (-z+x) - 2 * q x‖ ≤ 2*M * ‖z‖^2 := by
  have ht (y : Plane) : ‖q (y+x) - q x - fderiv ℝ q x y‖ ≤ M * ‖y‖^2 := by
    have hb (p : Plane) (hp : p ∈ closedBall x ‖y‖) :
        ‖fderiv ℝ q p - fderiv ℝ q x‖ ≤ M * ‖y‖ := by
      rw [mem_closedBall, dist_eq_norm] at hp
      exact (hd x p).trans (mul_le_mul_of_nonneg_left hp hm)
    have hy : y+x ∈ closedBall x ‖y‖ := by
      simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_right, le_refl]
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le' (fun p _ => hq p) hb
      (convex_closedBall x ‖y‖) (mem_closedBall_self (norm_nonneg _)) hy
    rw [add_sub_cancel_right, mul_assoc, ← sq] at h
    exact h
  have hn := ht (-z)
  rw [map_neg, norm_neg] at hn
  have he : q (z+x) + q (-z+x) - 2 * q x =
      (q (z+x) - q x - fderiv ℝ q x z) + (q (-z+x) - q x - -fderiv ℝ q x z) := by ring
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add (ht z) hn).trans_eq (by ring))

/-- Exact formula for the multiplier, using the L² representative only
on the spectral side. -/
theorem multiplier (β : 𝓢(Plane,ℂ)) {h ε : ℝ} (hh : 0 < h) (he : 0 < ε)
    (v : Signal) {q : Plane → ℂ} (hv : (v : Plane → ℂ) =ᵐ[volume] q)
    (hi : Integrable q) (x : Plane) :
    𝓕⁻ (low β h ε v) x = ∫ y, 𝓕 β y * q ((h/ε) • y + x) := by
  let r := h/ε
  have hr : 0 < r := div_pos hh he
  let f := fun y : Plane => q (r • y + x)
  have fi : Integrable f := (hi.comp_add_right x).comp_smul hr.ne'
  have hrep : ⇑(𝓕 v : Signal) =ᵐ[volume] 𝓕 q := by
    filter_upwards [P1RayFourier.integral_rep v (hi.congr hv.symm)] with ξ hξ
    exact hξ.trans (Real.fourier_congr_ae hv ξ)
  have dual : (∫ y, 𝓕 β y * f y) = ∫ η, β η * 𝓕 f η := by
    have hs := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ Plane) Real.continuous_fourierChar continuous_inner (show Integrable (β : Plane → ℂ) from β.integrable) fi
    rw [show (innerₗ Plane).flip = innerₗ Plane by ext p q; exact real_inner_comm p q] at hs
    exact hs
  change _ = ∫ y, 𝓕 β y * f y
  rw [dual,Real.fourierInv_eq]
  let G (ξ : Plane) := Real.fourierChar (inner ℝ ξ x) • (β (r • ξ) * 𝓕 q ξ)
  have hg : (∫ ξ, Real.fourierChar (inner ℝ ξ x) • low β h ε v ξ) = ∫ ξ, G ξ := by
    refine integral_congr_ae ?_
    filter_upwards [hrep] with ξ hξ
    simp only [low,hξ,G,r]
  rw [hg]
  have hs := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Plane) G hr.le
  rw [show Module.finrank ℝ Plane = 2 from finrank_euclideanSpace_fin] at hs
  apply_fun (fun a : ℂ => r^2 • a) using smul_right_injective ℂ (pow_ne_zero 2 hr.ne')
  dsimp only
  rw [← hs, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  let Q := fun y : Plane => q (y+x)
  have hscale : 𝓕 f η = (r^2)⁻¹ • 𝓕 Q (r⁻¹ • η) := by
    let F (y : Plane) := Real.fourierChar (-inner ℝ y (r⁻¹ • η)) • Q y
    have h := Measure.integral_comp_smul_of_nonneg (volume : Measure Plane) F r (hR:=hr.le)
    rw [show Module.finrank ℝ Plane = 2 from finrank_euclideanSpace_fin] at h
    rw [Real.fourier_eq,Real.fourier_eq]
    refine Eq.trans (integral_congr_ae ?_) h
    filter_upwards with y
    unfold F
    rw [real_inner_smul_left, real_inner_smul_right, mul_inv_cancel_left₀ hr.ne']
  have hshift : 𝓕 Q (r⁻¹ • η) = Real.fourierChar (inner ℝ x (r⁻¹ • η)) • 𝓕 q (r⁻¹ • η) :=
    congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
      volume (innerₗ Plane) q x) (r⁻¹ • η)
  dsimp only [G]
  rw [smul_inv_smul₀ hr.ne',hscale,hshift,real_inner_comm x,
    mul_smul_comm (r^2)⁻¹,smul_inv_smul₀ (pow_ne_zero 2 hr.ne')]
  simp [Circle.smul_def,mul_left_comm]

/-- O(h²) in the pointwise norm. The last spatial cutoff can be any
function bounded by one and equal to one on the support of q. -/
theorem even_error (β : 𝓢(Plane,ℂ)) (hb : β 0 = 1) (hs : ∀ y, β (-y) = β y)
    {h ε : ℝ} (hh : 0 < h) (he : 0 < ε)
    (v : Signal) {q : Plane → ℂ} (hv : (v : Plane → ℂ) =ᵐ[volume] q)
    (hi : Integrable q) (hq : Differentiable ℝ q) {M : ℝ} (hm : 0 ≤ M)
    (hd : ∀ x y, ‖fderiv ℝ q y - fderiv ℝ q x‖ ≤ M * ‖y-x‖)
    (θ : Plane → ℂ) (ht : ∀ x, ‖θ x‖ ≤ 1) (hσ : ∀ x, q x ≠ 0 → θ x = 1)
    (x : Plane) :
    ‖q x - θ x * 𝓕⁻ (low β h ε v) x‖ ≤ M * moment β / ε^2 * h^2 := by
  let g := fun y : Plane => q ((h/ε) • y + x)
  let A := fun y : Plane => 𝓕 β y * g y
  have hg : Integrable g := (hi.comp_add_right x).comp_smul (div_pos hh he).ne'
  have hA : Integrable A := by
    refine (hg.norm.const_mul (∫ z, ‖β z‖)).mono
      ((𝓕 β).integrable.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Filter.Eventually.of_forall ?_)
    intro y
    have hk : ‖𝓕 β y‖ ≤ ∫ z, ‖β z‖ :=
      VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume (innerₗ Plane) β y
    unfold A
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)
  have hB : Integrable (fun y => 𝓕 β y * (2 * q x)) := (𝓕 β).integrable.mul_const _
  have hmaj := ((𝓕 β).integrable_pow_mul volume 2).const_mul (2*M * (h/ε)^2)
  have haux : ‖∫ y, A y + A (-y) - 𝓕 β y * (2 * q x)‖ ≤
      ∫ y : Plane, 2*M * (h/ε)^2 * (‖y‖^2 * ‖𝓕 β y‖) := by
    refine norm_integral_le_of_norm_le hmaj (Filter.Eventually.of_forall ?_)
    intro y
    unfold A g
    rw [symmetric β hs, smul_neg, ← mul_add, ← mul_sub, norm_mul]
    refine (mul_le_mul_of_nonneg_left (centered hq hm hd x ((h/ε) • y))
      (norm_nonneg _)).trans_eq ?_
    rw [norm_smul,Real.norm_of_nonneg (div_pos hh he).le]
    ring
  have hAB : Integrable (fun y => A y + A (-y)) := hA.add hA.comp_neg
  rw [integral_sub hAB hB, integral_add hA hA.comp_neg,
    integral_neg_eq_self A, integral_mul_const, mass β hb, one_mul, integral_const_mul] at haux
  let u := 𝓕⁻ (low β h ε v) x
  have hform : (∫ y, A y) = u := (multiplier β hh he v hv hi x).symm
  rw [hform,show u + u - 2 * q x = 2 * (u - q x) by ring,norm_mul,
    show ‖(2:ℂ)‖ = (2:ℝ) by norm_num] at haux
  have hθ : θ x * q x = q x := by
    by_cases hx : q x = 0
    · simp [hx]
    rw [hσ x hx,one_mul]
  change ‖q x - θ x * u‖ ≤ _
  rw [← norm_sub_rev, ← hθ, ← mul_sub,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (ht x)).trans ?_
  unfold moment
  rw [div_pow] at haux
  rw [show M * (∫ y : Plane, ‖y‖^2 * ‖𝓕 β y‖) / ε^2 * h^2 =
    M * (h^2/ε^2) * (∫ y : Plane, ‖y‖^2 * ‖𝓕 β y‖) by ring]
  linarith only [haux]

#print axioms even_error

#print axioms symmetric
#print axioms mass
#print axioms centered
#print axioms multiplier
end Helmholtz.P1Even
end

