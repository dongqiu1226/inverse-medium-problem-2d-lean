import NextB2Data
import Helmholtz.P1S5Riesz

/-! Complex off-diagonal Gaussian pairing, in Mathlib's cycles convention.
This argument needs no smoothness of the density. In particular it
applies to the L² representative of the weighted contrast. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data MeasureTheory Filter FourierTransform
open Helmholtz.P1S5Riesz (gauss phase phase_norm kernel_cont kernel_pos kernel_average
  gauss_fourier gauss_integrable localKernel local_int local_nonneg off_diag off_point)
open scoped Real ComplexConjugate
set_option maxHeartbeats 1500000

theorem complex_average {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {f : X → ℂ} {z : X → Plane}
    (hf : Measurable f) (hz : Measurable z) (hn : ∀ᵐ x ∂μ, z x ≠ 0)
    (hi : Integrable (fun x => f x * ((‖z x‖⁻¹:ℝ):ℂ)) μ) :
    (∫ x, f x * ((‖z x‖⁻¹:ℝ):ℂ) ∂μ) = ∫ s, ∫ x, f x * gauss s (z x) ∂μ := by
  let A := fun p : X × ℝ => f p.1 * gauss p.2 (z p.1)
  have hm : AEStronglyMeasurable A (μ.prod volume) :=
    ((hf.comp measurable_fst).mul (Complex.continuous_ofReal.measurable.comp
      (kernel_cont.measurable.comp (measurable_snd.prodMk
        (hz.comp measurable_fst))))).aestronglyMeasurable
  have hv : Integrable A (μ.prod volume) := by
    apply (integrable_prod_iff hm).mpr
    constructor
    · filter_upwards [hn] with x hx
      exact (kernel_average hx).1.ofReal.const_mul (f x)
    refine hi.norm.congr ?_
    filter_upwards [hn] with x hx
    change ‖f x * ((‖z x‖⁻¹:ℝ):ℂ)‖ = ∫ s, ‖f x * gauss s (z x)‖
    simp only [gauss,norm_mul,Complex.norm_real,Real.norm_of_nonneg (kernel_pos _ _).le,
      integral_const_mul,(kernel_average hx).2,Real.norm_of_nonneg (by positivity : 0 ≤ ‖z x‖⁻¹)]
  calc
    _ = ∫ x, ∫ s, f x * gauss s (z x) ∂volume ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hn] with x hx
      unfold gauss
      rw [integral_const_mul,integral_complex_ofReal,(kernel_average hx).2]
    _ = _ := integral_integral_swap hv

def direct (p q : SpectrumE) (ξ : Plane) (w : Plane × Plane) :=
  phase w.1 ξ * p w.1 * q w.2

def double (p q : SpectrumE) (ξ : Plane) (s : ℝ) (w : Plane × Plane) (z : Plane) :=
  direct p q ξ w * (phase z (w.2-w.1)*gauss (-s) z)

theorem direct_meas {p q : SpectrumE} (hp : Measurable p) (hq : Measurable q)
    (ξ : Plane) : Measurable (direct p q ξ) := by
  unfold SpectrumE at p q
  unfold direct phase
  fun_prop

theorem double_int {p q : SpectrumE} (hp : Integrable p) (hq : Integrable q)
    (ξ : Plane) (s : ℝ) :
    Integrable (Function.uncurry (double p q ξ s)) ((volume.prod volume).prod volume) := by
  have hi := (hp.norm.mul_prod hq.norm).mul_prod (gauss_integrable (-s)).norm
  refine hi.mono' ?_ ?_
  · have h₁ : Continuous (fun w : (Plane × Plane) × Plane => phase w.1.1 ξ) := by
      unfold phase;fun_prop
    have h₂ : Continuous (fun w : (Plane × Plane) × Plane => phase w.2 (w.1.2-w.1.1)) := by
      unfold phase;fun_prop
    exact ((h₁.aestronglyMeasurable.mul hp.aestronglyMeasurable.comp_fst.comp_fst).mul
      hq.aestronglyMeasurable.comp_snd.comp_fst).mul
      (h₂.aestronglyMeasurable.mul (gauss_integrable (-s)).aestronglyMeasurable.comp_snd)
  filter_upwards with w
  simp only [Function.uncurry,double,direct,norm_mul,phase_norm,one_mul,le_refl]

theorem double_physical (p q : SpectrumE) (ξ : Plane) (s : ℝ) (w : Plane × Plane) :
    (∫ z, double p q ξ s w z) = direct p q ξ w * gauss s (w.1-w.2) := by
  unfold double
  rw [integral_const_mul]
  have he := congrFun (gauss_fourier (-s)) (w.2-w.1)
  rw [neg_neg,Real.fourier_eq'] at he
  have hs : gauss s (w.2-w.1) = gauss s (w.1-w.2) := by
    unfold gauss P1S5Riesz.kernel
    rw [norm_sub_rev]
  rw [← hs]
  exact congrArg (fun t : ℂ => direct p q ξ w*t) he

theorem modulate (x y ξ z : Plane) :
    phase x ξ * phase z (y-x) = phase x (ξ-z)*phase y z := by
  unfold phase
  rw [← Complex.exp_add,← Complex.exp_add,real_inner_comm (y-x) z,inner_sub_left,
    inner_sub_right]
  congr 1
  push_cast
  ring

theorem double_spectral (p q : SpectrumE) (ξ : Plane) (s : ℝ) (z : Plane) :
    (∫ w, double p q ξ s w z ∂(volume.prod volume)) =
      (𝓕 p (ξ-z) * 𝓕 q z) * gauss (-s) z := by
  have h : (fun w => double p q ξ s w z) = fun w : Plane × Plane =>
      ((phase w.1 (ξ-z)*p w.1)*(phase w.2 z*q w.2))*gauss (-s) z := by
    funext w
    unfold double direct
    rw [show phase w.1 ξ * p w.1 * q w.2 * (phase z (w.2-w.1)*gauss (-s) z) =
      phase w.1 ξ*phase z (w.2-w.1)*(p w.1*q w.2*gauss (-s) z) by ring,modulate]
    ring
  rw [h,integral_mul_const,integral_prod_mul (fun x => phase x (ξ-z)*p x)
    (fun y => phase y z*q y),Real.fourier_eq',Real.fourier_eq']
  rfl

theorem double_swap {p q : SpectrumE} (hp : Integrable p) (hq : Integrable q)
    (ξ : Plane) (s : ℝ) :
    (∫ w, direct p q ξ w * gauss s (w.1-w.2) ∂(volume.prod volume)) =
      ∫ z, (𝓕 p (ξ-z) * 𝓕 q z) * gauss (-s) z := by
  simpa only [double_physical,double_spectral] using
    integral_integral_swap (double_int hp hq ξ s)

end Helmholtz.Simple.Upper.HalfOrder
end
