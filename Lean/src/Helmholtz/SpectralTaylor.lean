import Helmholtz.SpectralInversion

/-!
# Even frequency cutoff for the C^(1,1) branch of Theorem 1.1

Unlike the H^(5/2) case, the estimate here uses cancellation in physical
space, not an absolute Fourier tail. A compactly supported frequency bump
has a Schwartz kernel whose second absolute moment is finite. The absence
of a linear error follows by reflection.
-/
noncomputable section
open MeasureTheory Metric FourierTransform
open scoped ContDiff

namespace Helmholtz.Nontrapping

def smoothCut : ContDiffBump (0 : Plane) :=
  ⟨1/turn, 2/turn, by unfold turn; positivity,
    div_lt_div_of_pos_right one_lt_two (by unfold turn; positivity)⟩

def cut : Plane → ℂ := Complex.ofRealCLM ∘ smoothCut

def bump : SchwartzMap Plane ℂ :=
  (show HasCompactSupport cut from smoothCut.hasCompactSupport.comp_left rfl).toSchwartzMap
    (show ContDiff ℝ ∞ cut from Complex.ofRealCLM.contDiff.comp smoothCut.contDiff)

def kernel (y : Plane) : ℂ := 𝓕 cut y

def moment : ℝ := ∫ y : Plane, ‖y‖^2 * ‖kernel y‖

theorem cut_integrable : Integrable cut := bump.integrable

theorem kernel_integrable : Integrable kernel := (𝓕 bump).integrable

theorem kernel_second : Integrable (fun y : Plane => ‖y‖^2 * ‖kernel y‖) :=
  (𝓕 bump).integrable_pow_mul volume 2

theorem moment_nonneg : 0 ≤ moment := integral_nonneg fun _ => by positivity

theorem kernel_even (y : Plane) : kernel (-y) = kernel y := by
  have he : (fun x : Plane => cut (-x)) = cut := by
    funext x
    simp only [cut, Function.comp_apply, smoothCut.neg]
  unfold kernel
  rw [← Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_comp_neg, he]

theorem kernel_mass : (∫ y, kernel y) = 1 := by
  have h0 : cut 0 = 1 := by
    have hc := smoothCut.one_of_mem_closedBall (mem_closedBall_self smoothCut.rIn_pos.le)
    simp [cut, hc]
  have h := cut_integrable.fourierInv_fourier_eq
    (show Integrable (𝓕 cut) volume from kernel_integrable)
    (show ContinuousAt cut 0 from bump.continuous.continuousAt)
  rw [Real.fourierInv_eq, h0] at h
  simpa [kernel] using h

/-- Pointwise C^(1,1) condition on the actual complexified difference.
A common derivative Lipschitz bound for each medium gives twice that
bound on the difference. -/
def derivativeControl (f : Plane → ℂ) (M : ℝ) : Prop :=
  Differentiable ℝ f ∧ ∀ x y : Plane, ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ M * ‖y-x‖

theorem quadratic_remainder {f : Plane → ℂ} {M : ℝ} (hm : 0 ≤ M)
    (hf : derivativeControl f M) (x y : Plane) :
    ‖f (y+x) - f x - fderiv ℝ f x y‖ ≤ M * ‖y‖^2 := by
  have hb (z : Plane) (hz : z ∈ closedBall x ‖y‖) :
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ M * ‖y‖ := by
    rw [mem_closedBall, dist_eq_norm] at hz
    exact (hf.2 x z).trans (mul_le_mul_of_nonneg_left hz hm)
  have hy : y+x ∈ closedBall x ‖y‖ := by
    simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_right, le_refl]
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le' (fun z _ => hf.1 z) hb
    (convex_closedBall x ‖y‖) (mem_closedBall_self (norm_nonneg _)) hy
  rw [add_sub_cancel_right, mul_assoc, ← sq] at h
  exact h

theorem centered_difference {f : Plane → ℂ} {M : ℝ} (hm : 0 ≤ M)
    (hf : derivativeControl f M) (x y : Plane) :
    ‖f (y+x) + f (-y+x) - 2 * f x‖ ≤ 2*M * ‖y‖^2 := by
  have h₁ := quadratic_remainder hm hf x y
  have h₂ := quadratic_remainder hm hf x (-y)
  rw [map_neg, norm_neg] at h₂
  have he : f (y+x) + f (-y+x) - 2 * f x =
      (f (y+x) - f x - fderiv ℝ f x y) + (f (-y+x) - f x - -fderiv ℝ f x y) := by ring
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

def shifted (f : Plane → ℂ) (x : Plane) (R : ℝ) (y : Plane) :=
  f (R⁻¹ • y + x)

def lowPart (f : Plane → ℂ) (x : Plane) (R : ℝ) :=
  ∫ y, kernel y * shifted f x R y

theorem shifted_integrable {f : Plane → ℂ} (hi : Integrable f) (x : Plane)
    {R : ℝ} (hr : 0 < R) : Integrable (shifted f x R) :=
  (hi.comp_add_right x).comp_smul (inv_ne_zero hr.ne')

theorem blended_integrable {f : Plane → ℂ} (hi : Integrable f) (x : Plane)
    {R : ℝ} (hr : 0 < R) : Integrable (fun y => kernel y * shifted f x R y) := by
  have hg := shifted_integrable hi x hr
  refine (hg.norm.const_mul (∫ z, ‖cut z‖)).mono
    (kernel_integrable.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Filter.Eventually.of_forall ?_)
  intro y
  have hk : ‖kernel y‖ ≤ ∫ z, ‖cut z‖ :=
    VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume (innerₗ Plane) cut y
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)

/-- Reflection cancels the first moment. This bound does not require
that the uncut Fourier transform be absolutely integrable. -/
theorem lowPart_error {f : Plane → ℂ} {M R : ℝ} (hm : 0 ≤ M)
    (hf : derivativeControl f M) (hi : Integrable f) (hr : 0 < R) (x : Plane) :
    ‖lowPart f x R - f x‖ ≤ M * moment * (R⁻¹)^2 := by
  let g := shifted f x R
  let A (y : Plane) := kernel y * g y
  have hA : Integrable A := blended_integrable hi x hr
  have hB : Integrable (fun y => kernel y * (2 * f x)) := kernel_integrable.mul_const _
  have hmaj := kernel_second.const_mul (2*M * (R⁻¹)^2)
  have h : ‖∫ y, A y + A (-y) - kernel y * (2 * f x)‖ ≤
      ∫ y : Plane, 2*M * (R⁻¹)^2 * (‖y‖^2 * ‖kernel y‖) := by
    refine norm_integral_le_of_norm_le hmaj (Filter.Eventually.of_forall ?_)
    intro y
    unfold A g shifted
    rw [kernel_even, smul_neg, ← mul_add, ← mul_sub, norm_mul]
    refine (mul_le_mul_of_nonneg_left (centered_difference hm hf x (R⁻¹ • y))
      (norm_nonneg _)).trans_eq ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le)]
    ring
  rw [integral_sub (show Integrable (fun y => A y + A (-y)) volume from hA.add hA.comp_neg) hB, integral_add hA hA.comp_neg,
    integral_neg_eq_self A, integral_mul_const, kernel_mass, one_mul, integral_const_mul] at h
  change ‖lowPart f x R + lowPart f x R - 2 * f x‖ ≤ 2*M * (R⁻¹)^2 * moment at h
  rw [show lowPart f x R + lowPart f x R - 2 * f x =
    2 * (lowPart f x R - f x) by ring, norm_mul] at h
  rw [show ‖(2:ℂ)‖ = (2:ℝ) by norm_num] at h
  linarith only [h]

#print axioms cut_integrable
#print axioms kernel_integrable
#print axioms kernel_second
#print axioms moment_nonneg
#print axioms kernel_even
#print axioms kernel_mass
#print axioms quadratic_remainder
#print axioms centered_difference
#print axioms shifted_integrable
#print axioms blended_integrable
#print axioms lowPart_error


/-- Fourier scaling and translation of the test function in lowPart. -/
theorem shifted_transform (f : Plane → ℂ) (x : Plane) {R : ℝ} (hr : 0 < R)
    (η : Plane) :
    ‖𝓕 (shifted f x R) η‖ = R^2 * ‖𝓕 f (R • η)‖ := by
  let g := f ∘ (fun y : Plane => y+x)
  have hscale : 𝓕 (shifted f x R) η = R^2 • 𝓕 g (R • η) := by
    let F (y : Plane) := Real.fourierChar (-inner ℝ y (R • η)) • g y
    have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Plane) F hr.le
    rw [show Module.finrank ℝ Plane = 2 from finrank_euclideanSpace_fin] at h
    rw [Real.fourier_eq, Real.fourier_eq]
    refine Eq.trans (integral_congr_ae ?_) h
    filter_upwards with y
    unfold F
    rw [real_inner_smul_left, real_inner_smul_right, inv_mul_cancel_left₀ hr.ne'] <;> rfl
  have hshift : 𝓕 g (R • η) = Real.fourierChar (inner ℝ x (R • η)) • 𝓕 f (R • η) :=
    congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
      volume (innerₗ Plane) f x) (R • η)
  rw [hscale, hshift, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg R),
    Circle.norm_smul]

theorem lowPart_dual {f : Plane → ℂ} (hi : Integrable f) (x : Plane) {R : ℝ}
    (hr : 0 < R) :
    lowPart f x R = ∫ η, cut η * 𝓕 (shifted f x R) η := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ Plane) Real.continuous_fourierChar continuous_inner
    cut_integrable (shifted_integrable hi x hr)
  have he : (innerₗ Plane).flip = innerₗ Plane := by
    ext x y
    exact real_inner_comm x y
  rw [he] at h
  exact h

theorem cut_unit (η : Plane) : ‖cut η‖ ≤ 1 := by
  have he : ‖cut η‖ = ‖smoothCut η‖ := Complex.ofRealLI.norm_map _
  rw [he, Real.norm_eq_abs, abs_of_nonneg smoothCut.nonneg]
  exact smoothCut.le_one

theorem cut_support {R : ℝ} (hr : 0 < R) (η : Plane)
    (hout : chart ((turn*R) • η) ∉ ball (0:ℂ) (2*R)) : cut η = 0 := by
  have ht : 0 < turn := by unfold turn; positivity
  rw [mem_ball, dist_zero_right, chart.norm_map, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_pos ht hr).le, not_lt] at hout
  have h : smoothCut.rOut ≤ dist η 0 := by
    rw [dist_zero_right]
    change 2/turn ≤ ‖η‖
    rw [div_le_iff₀ ht]
    apply le_of_mul_le_mul_right _ hr
    linarith only [hout]
  simp [cut, smoothCut.zero_of_le_dist h]

/-- The indicator is on the angular ball. Its Jacobian factor is
(2πR)^(-2), the scaled transform contributes 2πR². -/
theorem lowPart_mass (u v : Data.Medium) (x : Plane) {R : ℝ} (hr : 0 < R) :
    ‖lowPart (mediumDifference u v) x R‖ ≤
      turn⁻¹ * ∫ ξ in ball (0:ℂ) (2*R), ‖mediumProfile u v ξ‖ := by
  have ht : 0 < turn := by unfold turn; positivity
  let B := ball (0:ℂ) (2*R)
  let W := B.indicator (fun ξ => ‖mediumProfile u v ξ‖)
  have hB : MeasurableSet B := measurableSet_ball
  have hw : Integrable W :=
    (((mass_integrable (profile_continuous u v) (2*R)).mono_set
      Metric.ball_subset_closedBall).integrable_indicator hB)
  let G := W ∘ chart
  have hg : Integrable G := (MeasureTheory.integrable_comp chart W).mpr hw
  have hmajor := (hg.comp_smul (mul_pos ht hr).ne').const_mul (R^2*turn)
  rw [lowPart_dual (difference_integrable u v) x hr]
  refine le_trans (norm_integral_le_of_norm_le hmajor (Filter.Eventually.of_forall ?_)) ?_
  · intro η
    let ξ := chart ((turn * R) • η)
    change _ ≤ R^2 * turn * W ξ
    by_cases hξ : ξ ∈ B
    · have he : turn * ‖mediumProfile u v ξ‖ = ‖𝓕 (mediumDifference u v) (R • η)‖ := by
        unfold ξ
        rw [mediumProfile, chart.symm_apply_apply, ← smul_smul turn R η,
          inv_smul_smul₀ ht.ne', norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ht.le),
          mul_inv_cancel_left₀ ht.ne']
      unfold W
      rw [Set.indicator_of_mem hξ, mul_assoc, he, norm_mul, shifted_transform _ _ hr]
      exact mul_le_of_le_one_left (by positivity) (cut_unit η)
    · unfold W
      rw [Set.indicator_of_notMem hξ, cut_support hr η hξ, zero_mul, norm_zero, mul_zero] <;> exact le_rfl
  · rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg _ G _ (hR := (mul_pos ht hr).le),
      show Module.finrank ℝ Plane = 2 from finrank_euclideanSpace_fin, smul_eq_mul]
    have hh : (∫ y : Plane, G y) = ∫ ξ in ball (0:ℂ) (2*R), ‖mediumProfile u v ξ‖ := by
      exact (MeasureTheory.integral_comp chart W).trans (integral_indicator hB)
    rw [hh]
    apply le_of_eq
    field_simp <;> ring

#print axioms shifted_transform
#print axioms lowPart_dual
#print axioms cut_unit
#print axioms cut_support
#print axioms lowPart_mass


theorem inversion_c11 {u v : Data.Medium} {M : ℝ} (hm : 0 ≤ M)
    (hf : derivativeControl (mediumDifference u v) M) (c Q : ℝ) :
    InversionInput (mediumProfile u v) 4 c Q
      (turn⁻¹ + M*moment) (Data.uniformError u v) := by
  intro t ht _
  have ht₀ := zero_lt_one.trans_le ht
  have hr : 0 < t^2 := by positivity
  have hturn : 0 < turn := by unfold turn; positivity
  have hmom := moment_nonneg
  let V := ∫ ξ in ball (0:ℂ) (2*t^2), ‖mediumProfile u v ξ‖
  have hv : 0 ≤ V := integral_nonneg fun _ => norm_nonneg _
  change Data.uniformError u v ≤ (turn⁻¹ + M*moment) * (V + (1/t)^4)
  apply uniform_of_pointwise (B := (turn⁻¹ + M*moment) * (V + (1/t)^4)) (by positivity)
  intro x
  let w := lowPart (mediumDifference u v) x (t^2)
  have he : ‖mediumDifference u v x - w‖ ≤ M * moment * (1/t)^4 := by
    rw [norm_sub_rev, show (1/t)^4 = ((t^2)⁻¹)^2 by
      rw [one_div, inv_pow, inv_pow, ← pow_mul] <;> rfl]
    exact lowPart_error hm hf (difference_integrable u v) hr x
  have hl : ‖w‖ ≤ turn⁻¹ * V := lowPart_mass u v x hr
  calc
    _ ≤ ‖mediumDifference u v x - w‖ + ‖w‖ := norm_le_norm_sub_add _ _
    _ ≤ M * moment * (1/t)^4 + turn⁻¹ * V := add_le_add he hl
    _ ≤ _ := by
      nlinarith only [mul_nonneg (inv_nonneg.mpr hturn.le)
          (show 0 ≤ (1/t)^4 by positivity), mul_nonneg (mul_nonneg hm hmom) hv]

/-- A bounded prior for small Q follows by applying the same estimate
at t=1 with the auxiliary numerical cutoff Q=2. -/
theorem prior_uniform_c11 {u v : Data.Medium} {P M : ℝ} (hp : 0 ≤ P) (hm : 0 ≤ M)
    (hf : derivativeControl (mediumDifference u v) M)
    (hi : Integrable (priorDensity 2 (mediumProfile u v)))
    (hb : (∫ x, priorDensity 2 (mediumProfile u v) x) ≤ P^2) :
    Data.uniformError u v ≤ (turn⁻¹ + M*moment) * (2 * Real.sqrt Real.pi * P + 1) := by
  have hturn : 0 < turn := by unfold turn; positivity
  have hmom := moment_nonneg
  have h := inversion_c11 hm hf 1 2 1 le_rfl (by norm_num)
  simp only [one_pow, mul_one, div_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity))
  obtain ⟨hd,he⟩ := medium_plancherel u v
  have h₀ := (prior_bounds (by norm_num : (0:ℝ) ≤ 2) hp hi hb).1
  have h₁ : (∫ x in ball (0:ℂ) 2, density (mediumProfile u v) x) ≤ P^2 := by
    refine (setIntegral_le_integral hd (Filter.Eventually.of_forall fun _ => sq_nonneg _)).trans ?_
    rw [← he]
    exact pow_le_pow_left₀ (norm_nonneg _) h₀ 2
  apply (sq_le_sq₀ (integral_nonneg fun _ => norm_nonneg _) (by positivity)).mp
  refine (disk_cauchy (profile_continuous u v) (by norm_num : (0:ℝ) < 2)
    Metric.ball_subset_closedBall).trans ?_
  rw [mul_pow (2 * Real.sqrt Real.pi), mul_pow (2:ℝ) (Real.sqrt Real.pi),
    Real.sq_sqrt Real.pi_pos.le]
  exact mul_le_mul_of_nonneg_left h₁ (by positivity)

#print axioms inversion_c11
#print axioms prior_uniform_c11
end Helmholtz.Nontrapping

namespace Helmholtz.Main
open Helmholtz.Data Helmholtz.Nontrapping

theorem spectral_priors_c11 {S : Set Medium} {P M : ℝ} (hp : 0 ≤ P) (hm : 0 ≤ M)
    (hf : ∀ u ∈ S, ∀ v ∈ S, derivativeControl (mediumDifference u v) M)
    (hi : ∀ u ∈ S, ∀ v ∈ S, Integrable (priorDensity 2 (mediumProfile u v)))
    (hb : ∀ u ∈ S, ∀ v ∈ S, (∫ x, priorDensity 2 (mediumProfile u v) x) ≤ P^2) :
    SpectralPriors S 4 2 P ((turn⁻¹ + M*moment)*(2 * Real.sqrt Real.pi * P + 1))
      (turn⁻¹ + M*moment) := by
  have hturn : 0 < turn := by unfold turn; positivity
  have hmom := moment_nonneg
  exact ⟨hp, by positivity,
    fun u hu v hv => prior_uniform_c11 hp hm (hf u hu v hv) (hi u hu v hv) (hb u hu v hv),
    hi, hb, fun u hu v hv c Q _ _ _ => inversion_c11 hm (hf u hu v hv) c Q⟩

/-- Theorem 1.1 for C^(1,1) data. The weighted H² bound and the
derivative Lipschitz control are still separate inputs. -/
theorem windows_c11_from_propositions {S : Set Medium} {F : Forward}
    {k₀ K₀ α P M : ℝ} (hk : 0 < k₀) (hK : k₀ < K₀) (hα : 0 < α) (hα' : α < 1)
    (hp : 0 ≤ P) (hm : 0 ≤ M)
    (hf : ∀ u ∈ S, ∀ v ∈ S, derivativeControl (mediumDifference u v) M)
    (hi : ∀ u ∈ S, ∀ v ∈ S, Integrable (priorDensity 2 (mediumProfile u v)))
    (hb : ∀ u ∈ S, ∀ v ∈ S, (∫ x, priorDensity 2 (mediumProfile u v) x) ≤ P^2)
    (r : RadialBlocks S F)
    (balls : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ C₀ U a : ℝ, 0 ≤ C₀ ∧ 0 < U ∧
      0 < a ∧ BallWindows S F k₀ ρ C₀ U a) :
    WindowConclusion S F k₀ K₀ α 2 (4/5) 2 :=
  windows_c11 hk hK (uniform_from_propositions hk hK (by norm_num)
    (spectral_priors_c11 hp hm hf hi hb) r balls) hα hα'

#print axioms spectral_priors_c11
#print axioms windows_c11_from_propositions
end Helmholtz.Main
end
