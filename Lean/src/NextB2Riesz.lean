import NextB2Gaussian

/-! A bilinear Riesz identity including a compact multiplier p. No
global L² claim is made about the order minus one primitive. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data MeasureTheory Filter FourierTransform Set Metric
open Helmholtz.P1S5Riesz (gauss phase phase_norm localKernel local_int local_nonneg
  off_diag off_point)
open Helmholtz.P1S5Symbol (Symbol)
open scoped Real
set_option maxHeartbeats 1900000

variable {p q : SpectrumE} {D : ℝ}

theorem direct_int (hp : Integrable p) (hq : Integrable q)
    (hmp : Measurable p) (hmq : Measurable q) {A : ℝ} (ha : ∀ x, ‖p x‖ ≤ A)
    (ξ : Plane) :
    Integrable (fun w => direct p q ξ w * ((‖w.1-w.2‖⁻¹:ℝ):ℂ))
      (volume.prod volume) := by
  have h₁ := hp.norm.mul_prod hq.norm
  have h₂ : Integrable (fun w : Plane × Plane => ‖q w.2‖*localKernel (w.1-w.2))
      (volume.prod volume) := hq.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
        local_int
  have h₀ := (norm_nonneg _).trans (ha 0)
  refine (h₁.add (h₂.const_mul A)).mono' ((direct_meas hmp hmq ξ).mul
    (Complex.continuous_ofReal.measurable.comp
      (measurable_fst.sub measurable_snd).norm.inv)).aestronglyMeasurable ?_
  filter_upwards with w
  change ‖direct p q ξ w * ((‖w.1-w.2‖⁻¹:ℝ):ℂ)‖ ≤ ‖p w.1‖*‖q w.2‖+
    A*(‖q w.2‖*localKernel (w.1-w.2))
  simp only [direct,norm_mul,phase_norm,one_mul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ ‖w.1-w.2‖⁻¹)]
  by_cases h : ‖w.1-w.2‖ ≤ 2
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [localKernel,indicator_of_mem (show w.1-w.2 ∈ closedBall (0:Plane) 2 by
      simpa [Metric.mem_closedBall] using h),mul_assoc]
    exact mul_le_mul_of_nonneg_right (ha _) (by positivity)
  refine le_trans ?_ (le_add_of_nonneg_right
    (mul_nonneg h₀ (mul_nonneg (norm_nonneg _) (local_nonneg _))))
  exact mul_le_of_le_one_right (by positivity)
    (inv_le_one_of_one_le₀ (by linarith))

theorem hat_cont (hp : Integrable p) : Continuous (𝓕 p) :=
  VectorFourier.fourierIntegral_continuous (L:=innerₗ Plane)
    Real.continuous_fourierChar continuous_inner hp

theorem hat_le (q : SpectrumE) (x : Plane) :
    ‖𝓕 q x‖ ≤ (∫ z, ‖q z‖) :=
  VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
    (innerₗ Plane) q x

theorem ordinary_int (hp : Symbol p D) (hd : 0 ≤ D) (hq : Integrable q) (ξ : Plane) :
    Integrable (fun z => 𝓕 p (ξ-z) * 𝓕 q z) := by
  refine (((hp.hat_int hd).norm.comp_sub_left ξ).mul_const (∫ z, ‖q z‖)).mono'
    (((hat_cont hp.integrable).comp (continuous_const.sub continuous_id)).mul
      (hat_cont hq)).aestronglyMeasurable ?_
  filter_upwards with z
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hat_le q z) (norm_nonneg _)

theorem spectral_int (hp : Symbol p D) (hd : 0 ≤ D) (hq : Integrable q) (ξ : Plane) :
    Integrable (fun z => 𝓕 p (ξ-z) * 𝓕 q z * ((‖z‖⁻¹:ℝ):ℂ)) := by
  let A := (∫ z, ‖p z‖)*(∫ z, ‖q z‖)
  have ha : 0 ≤ A := mul_nonneg (integral_nonneg fun _ => norm_nonneg _)
    (integral_nonneg fun _ => norm_nonneg _)
  have hm : Continuous (fun z => 𝓕 p (ξ-z) * 𝓕 q z) :=
    ((hat_cont hp.integrable).comp (continuous_const.sub continuous_id)).mul (hat_cont hq)
  refine ((ordinary_int hp hd hq ξ).norm.add (local_int.const_mul A)).mono'
    (hm.measurable.mul (Complex.continuous_ofReal.measurable.comp
      continuous_norm.measurable.inv)).aestronglyMeasurable ?_
  filter_upwards with z
  change ‖𝓕 p (ξ-z) * 𝓕 q z * ((‖z‖⁻¹:ℝ):ℂ)‖ ≤ ‖𝓕 p (ξ-z) * 𝓕 q z‖+A*localKernel z
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ ‖z‖⁻¹)]
  by_cases h : ‖z‖ ≤ 2
  · refine le_trans ?_ (le_add_of_nonneg_left (norm_nonneg _))
    rw [localKernel,indicator_of_mem (show z ∈ closedBall (0:Plane) 2 by
      simpa [Metric.mem_closedBall] using h),norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hat_le _ _) (hat_le _ _)
      (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)) (by positivity)
  exact (mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ (by linarith))).trans
    (le_add_of_nonneg_right (mul_nonneg ha (local_nonneg _)))

def potential (q : SpectrumE) (x : Plane) : ℂ := ∫ y, q y*((‖x-y‖⁻¹:ℝ):ℂ)

theorem riesz_bilinear (hp : Symbol p D) (hd : 0 ≤ D) (hq : Integrable q)
    (hm : Measurable q) (ξ : Plane) :
    𝓕 (fun x => p x * potential q x) ξ =
      ∫ z, 𝓕 p (ξ-z) * 𝓕 q z * ((‖z‖⁻¹:ℝ):ℂ) := by
  obtain ⟨A,ha⟩ := hp.2.1.exists_bound_of_continuous hp.1.continuous
  have h := direct_int hp.integrable hq hp.1.continuous.measurable hm ha ξ
  have hk : Measurable (fun z => 𝓕 p (ξ-z)*𝓕 q z) :=
    ((hat_cont hp.integrable).measurable.comp (measurable_const.sub measurable_id)).mul
      (hat_cont hq).measurable
  have h₁ := complex_average (direct_meas hp.1.continuous.measurable hm ξ)
    (measurable_fst.sub measurable_snd) off_diag h
  have h₂ := complex_average (z:=id) hk measurable_id (off_point 0) (spectral_int hp hd hq ξ)
  let F := fun t => ∫ z, 𝓕 p (ξ-z)*𝓕 q z*gauss t z
  calc
    _ = ∫ w, direct p q ξ w * ((‖w.1-w.2‖⁻¹:ℝ):ℂ) ∂(volume.prod volume) := by
      rw [integral_prod _ h,Real.fourier_eq']
      refine integral_congr_ae (Eventually.of_forall ?_)
      intro x
      change phase x ξ * (p x * potential q x) = _
      rw [potential,← integral_const_mul,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      unfold direct
      ring
    _ = ∫ t, F (-t) := h₁.trans
      (integral_congr_ae (Eventually.of_forall (double_swap hp.integrable hq ξ)))
    _ = _ := (integral_neg_eq_self F volume).trans h₂.symm

end Helmholtz.Simple.Upper.HalfOrder
end
