import Helmholtz.FourierCone

/-! Appendix B.1, lines 2913–2932, classification C. -/
noncomputable section
open MeasureTheory Set Filter
namespace Helmholtz.Concentration.Lines

/-- Full Jacobian in the variables (x,η) ↦ (η x,η). -/
def pull (f : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : ℂ :=
  ((|z.2| : ℝ) : ℂ) * f (z.2*z.1,z.2)

theorem horizontal_mass (f : ℝ × ℝ → ℂ) {η : ℝ} (hη : η ≠ 0) :
    (∫ x : ℝ, ‖pull f (x,η)‖) = ∫ t : ℝ, ‖f (t,η)‖ := by
  change (∫ x : ℝ, ‖((|η| : ℝ) : ℂ) * f (η*x,η)‖) = _
  simp_rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun t => ‖f (t,η)‖) η,
    smul_eq_mul, abs_inv, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hη), one_mul]

/-- Fubini is justified by the transformed L¹ mass. No bound on individual
slices uniform near η = 0 is assumed. -/
theorem pull_integrable {f : ℝ × ℝ → ℂ} (hc : Continuous f)
    (hi : Integrable f pairMeasure) : Integrable (pull f) pairMeasure := by
  have h : Continuous (pull f) := by unfold pull; fun_prop
  apply (integrable_prod_iff' h.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [hi.prod_left_ae, (show ∀ᵐ t : ℝ, t ≠ 0 by simp [ae_iff])] with η hη hne
    exact (hη.comp_mul_left' hne).const_mul ((|η| : ℝ) : ℂ)
  · apply hi.integral_norm_prod_right.congr
    filter_upwards [(show ∀ᵐ t : ℝ, t ≠ 0 by simp [ae_iff])] with η hne
    exact (horizontal_mass f hne).symm

theorem pull_integral {f : ℝ × ℝ → ℂ} (hc : Continuous f)
    (hi : Integrable f pairMeasure) :
    (∫ z : ℝ × ℝ, pull f z ∂pairMeasure) = ∫ z : ℝ × ℝ, f z ∂pairMeasure := by
  rw [integral_prod_symm _ (pull_integrable hc hi), integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards [(show ∀ᵐ t : ℝ, t ≠ 0 by simp [ae_iff])] with η hne
  change (∫ x : ℝ, ((|η| : ℝ) : ℂ) * f (η*x,η)) = _
  have hn : ((|η| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (abs_ne_zero.mpr hne)
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun t => f (t,η)) η,
    abs_inv, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

def reconstructed (F : Plane → ℂ) (z : Plane) : ℝ := (inverseSlice F z).re

theorem reconstructed_strip {F : Plane → ℂ} {c : ℝ}
    (hs : tsupport (inverseSlice F) ⊆ {z : Plane | |z 0| ≤ c}) :
    tsupport (reconstructed F) ⊆ {z : Plane | |z 0| ≤ c} := by
  apply closure_minimal _ (isClosed_le (by fun_prop) continuous_const)
  intro z hz
  apply hs
  apply subset_closure
  intro h
  apply hz
  change inverseSlice F z = 0 at h
  simp only [reconstructed,h,Complex.zero_re]

def kernel (F : Plane → ℂ) (s : Plane) (z : ℝ × ℝ) : ℂ :=
  modulated (hat F) (-s) (shear 0 z)

/-- Lines 2915–2917, 2927–2930. Both unitary one-dimensional factors
are retained, and the signs match the angular-frequency convention. -/
theorem slice_kernel (F : Plane → ℂ) (s : Plane) (x : ℝ) :
    inverseSlice F !₂[x,s 1+s 0*x] =
      ((2*Real.pi : ℝ) : ℂ)⁻¹ * ∫ η : ℝ, pull (kernel F s) (x,η) := by
  have hr : root * root = ((2*Real.pi : ℝ) : ℂ) := by
    unfold root
    rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (by positivity)]
  unfold inverseSlice
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with η
  have hw : wave (-((s 1+s 0*x)*η)) = wave (inner ℝ (shear 0 (η*x,η)) (-s)) := by
    congr 1
    rw [inner_neg_right, PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply,
      Real.inner_apply]
    change -((s 1+s 0*x)*η) = -((0*η+η*x)*s 0+η*s 1)
    ring
  change root⁻¹ * (wave (-((s 1+s 0*x)*η)) * (((|η| : ℝ) : ℂ) / root * hat F !₂[η*x,η])) =
    ((2*Real.pi : ℝ) : ℂ)⁻¹ * (((|η| : ℝ) : ℂ) * (wave (inner ℝ (shear 0 (η*x,η)) (-s)) *
      hat F (shear 0 (η*x,η))))
  have he : shear 0 (η*x,η) = (!₂[η*x,η] : Plane) := by simp [shear]
  rw [← hw, he, ← hr, mul_inv, div_eq_mul_inv]
  ring

/-- Lines 2925–2932. The real line integral equals the real part of the
ordinary double Fourier transform at -s. This lemma needs no inversion law. -/
theorem line_double_hat {F : Plane → ℂ} (hc : Continuous (hat F))
    (hi : Integrable (hat F) volume) (s : Plane) :
    lineIntegral (reconstructed F) s = (hat (hat F) (-s)).re := by
  let f := kernel F s
  let N : ℂ := ((2*Real.pi : ℝ) : ℂ)⁻¹
  have hcomp : Continuous (shear 0) := by
    have he : shear 0 = fun z : ℝ × ℝ => Moments.point z.1 z.2 := by
      funext z
      simp [shear,Moments.point_eq]
    rw [he]
    unfold Moments.point
    fun_prop
  have hf : Continuous f := by
    unfold f kernel modulated wave
    fun_prop
  have h := preserve 0
  have hm := modulated_integrable hi (-s)
  have hfi : Integrable f pairMeasure := h.integrable_comp_of_integrable hm
  have hpi := pull_integrable hf hfi
  have hh : (∫ z : ℝ × ℝ, f z ∂pairMeasure) = ∫ z : Plane, modulated (hat F) (-s) z := by
    have he := integral_map (f := modulated (hat F) (-s)) h.measurable.aemeasurable
      (by rw [h.map_eq]; exact hm.aestronglyMeasurable)
    rw [h.map_eq] at he
    exact he.symm
  have hi' : Integrable (fun x : ℝ => N * ∫ η : ℝ, pull f (x,η)) volume :=
    hpi.integral_prod_left.const_mul N
  unfold lineIntegral reconstructed
  simp_rw [slice_kernel]
  change (∫ x : ℝ, (N * ∫ η : ℝ, pull f (x,η)).re) =
    (N * ∫ z : Plane, modulated (hat F) (-s) z).re
  exact (integral_re hi').trans (by
    rw [integral_const_mul, ← integral_prod _ hpi, pull_integral hf hfi, hh]
    rfl)

open FourierTransform

/-- Convert the angular convention to the public Fourier transform. -/
theorem angular_scale (F : Plane → ℂ) (w : Plane) :
    hat F ((2*Real.pi) • w) = ((2*Real.pi : ℝ) : ℂ)⁻¹ * (𝓕 F) w := by
  rw [hat, Real.fourier_eq']
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  rw [real_inner_smul_right, smul_eq_mul]
  apply congrArg (fun t : ℂ => Complex.exp t * F z)
  push_cast
  ring

theorem hat_continuous {F : Plane → ℂ} (hi : Integrable F volume) : Continuous (hat F) := by
  have h : Continuous (𝓕 F) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hi
  have e : hat F = fun x => ((2*Real.pi : ℝ) : ℂ)⁻¹ * (𝓕 F) ((2*Real.pi)⁻¹ • x) := by
    funext x
    rw [← angular_scale, smul_inv_smul₀ (by positivity : (2*Real.pi:ℝ) ≠ 0)]
  rw [e]
  fun_prop

/-- Lines 2928–2932. The dilation has Jacobian (2π)² in dimension two.
The only analytic inversion step is Mathlib's Continuous.fourierInv_fourier_eq. -/
theorem angular_inversion {F : Plane → ℂ} (hc : Continuous F)
    (hi : Integrable F volume) (hh : Integrable (hat F) volume) (s : Plane) :
    hat (hat F) (-s) = F s := by
  let a : ℝ := 2*Real.pi
  let A : ℂ := (a:ℂ)
  have ha : 0 < a := by unfold a; positivity
  have hA : A ≠ 0 := by unfold A; exact_mod_cast ha.ne'
  have hf : Integrable (𝓕 F) volume := by
    have eq : (𝓕 F) = fun w => A * hat F (a • w) := by
      funext w
      unfold a
      rw [angular_scale]
      exact (mul_inv_cancel_left₀ hA _).symm
    rw [eq]
    exact (hh.comp_smul ha.ne').const_mul A
  let B := modulated (hat F) (-s)
  have hd : (∫ x : Plane, B (a • x)) = (A^2)⁻¹ * ∫ z : Plane, B z := by
    rw [Measure.integral_comp_smul volume B a, finrank_euclideanSpace_fin,
      abs_of_pos (by positivity : 0 < (a^2)⁻¹), Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_pow]
  have he (x : Plane) : B (a • x) =
      A⁻¹ * (Complex.exp ((↑(2*Real.pi*inner ℝ x s) : ℂ)*Complex.I) • (𝓕 F) x) := by
    unfold B modulated wave
    have he₁ : hat F (a • x) = A⁻¹ * (𝓕 F) x := angular_scale F x
    rw [inner_neg_right, real_inner_smul_left, he₁, smul_eq_mul]
    have he₂ : -Complex.I * ((-(a * inner ℝ x s):ℝ):ℂ) =
        ((2*Real.pi*inner ℝ x s:ℝ):ℂ) * Complex.I := by unfold a; push_cast; ring
    rw [he₂]
    ring
  have he' : (A^2)⁻¹ * (∫ z : Plane, B z) = A⁻¹ * F s := by
    rw [← hd, ← congrFun (hc.fourierInv_fourier_eq hi hf) s, Real.fourierInv_eq']
    simp_rw [he]
    rw [integral_const_mul]
  change A⁻¹ * (∫ z : Plane, B z) = F s
  apply mul_left_cancel₀ (inv_ne_zero hA)
  rw [← mul_assoc, ← pow_two, inv_pow]
  exact he'

/-- No Radon identity is required as an input. The original Fourier
inversion conditions imply it for every slope and every intercept. -/
theorem line_from_inversion {F : Plane → ℂ} (hc : Continuous F)
    (hi : Integrable F volume) (hh : Integrable (hat F) volume) (s : Plane) :
    lineIntegral (reconstructed F) s = (F s).re := by
  rw [line_double_hat (hat_continuous hi) hh, angular_inversion hc hi hh]

/-- Remaining construction at order l = 2D. The integrability of the
Fourier transform, regularity and vertical decay of this specific inverse
slice, and the estimates on the Cauchy boundary product are still C targets. -/
theorem candidate_reconstruction {c K : ℝ} {r D : ℕ}
    (hc : 0 < c) (hr : 6 ≤ r) (hD : max 20 (r+8) ≤ D)
    (hG : ContDiff ℝ D (Poles.candidate c (2*D)))
    (hg : ∃ C : ℝ, 0 < C ∧ ∀ i ≤ D, ∀ z : Plane,
      ‖iteratedFDeriv ℝ i (Poles.candidate c (2*D)) z‖ ≤ C * ((1 + |z 0| + |z 1|)^D)⁻¹)
    (hl : ∀ v : ℝ, |v| < 1/c → ∀ x freq : ℝ, freq < 0 →
      lineMode (Poles.candidate c (2*D)) v x freq = 0)
    (hh : Integrable (hat (imagPart (Poles.candidate c (2*D)))) volume)
    (hq : ContDiff ℝ r (reconstructed (imagPart (Poles.candidate c (2*D)))))
    (hK : 0 ≤ K)
    (hdec : ∀ x y : ℝ, |reconstructed (imagPart (Poles.candidate c (2*D))) !₂[x,y]| *
      (1 + |y|)^2 ≤ K) :
    AreaWitness c r D (reconstructed (imagPart (Poles.candidate c (2*D))))
      (Poles.candidate c (2*D)) := by
  have d : 4 ≤ D := by omega
  obtain ⟨hhalf, hs⟩ := strip_of_lines hc d hG hg hl
  refine Poles.finish_slices hc hr hq (reconstructed_strip hs) hK hdec ?_ hhalf hG hg
  let G := Poles.candidate c (2*D)
  obtain ⟨C,hC,h⟩ := hg
  have hi : Integrable G volume :=
    integrable_of_decay d hG.continuous hC.le
      (fun z => by simpa only [norm_iteratedFDeriv_zero] using h 0 (Nat.zero_le D) z)
  have hF : Continuous (imagPart G) := by
    have : Continuous G := hG.continuous
    unfold imagPart
    fun_prop
  have hfi : Integrable (imagPart G) volume := by
    refine hi.norm.mono' hF.aestronglyMeasurable ?_
    filter_upwards with z
    simpa only [imagPart, Complex.norm_real, Real.norm_eq_abs] using
      (Complex.abs_im_le_norm (G z))
  intro s
  rw [line_from_inversion hF hfi hh]
  exact Complex.ofReal_re _

#print axioms horizontal_mass
#print axioms pull_integrable
#print axioms pull_integral
#print axioms reconstructed_strip
#print axioms slice_kernel
#print axioms line_double_hat
#print axioms angular_scale
#print axioms hat_continuous
#print axioms angular_inversion
#print axioms line_from_inversion
#print axioms candidate_reconstruction
end Helmholtz.Concentration.Lines
end
