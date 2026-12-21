import HourARow

/-! Exact spectral support of the contracted product in Proposition 4.1.
A scalar column computation is lifted to the two-angle space by testing
against the very same row tensors that occur in the integral. This avoids
a finite-rank hypothesis on the angular test. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain
open MeasureTheory Filter FourierTransform Metric
open Helmholtz.Radial.Circle (CircleL2)
open Helmholtz.Paper.SmoothRows (RowFamily)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

def LowColumn (f : Plane → ℂ) (h B : ℝ) : Prop :=
  Continuous f ∧ Integrable f ∧
    ∀ ξ : Plane, 2*B < ‖(turn*h) • ξ‖ → 𝓕 f ξ = 0

def LowRows (r : RowFamily) (h B : ℝ) : Prop :=
  boundedRow r ∧ ∀ a : CircleL2, LowColumn (fun x => inner ℂ a (r x)) h B

variable {h B : ℝ} {f g : Plane → ℂ} {r s : RowFamily}

theorem lowColumn_integrable (hh : 0 < h) (hf : LowColumn f h B) :
    Integrable (𝓕 f) := by
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ Plane)
      Real.continuous_fourierChar continuous_inner hf.2.1
  have ht := mul_pos turn_pos hh
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Plane) (2*B/(turn*h)))
  intro ξ hξ
  simp only [mem_closedBall,dist_zero_right,not_le] at hξ
  apply hf.2.2
  rw [norm_smul,Real.norm_of_nonneg ht.le,mul_comm]
  simpa only [mul_comm] using (div_lt_iff₀ ht).mp hξ

theorem phase_norm_one (x ξ : Plane) : ‖phase x ξ‖ = 1 := by
  simp [phase,Complex.norm_exp,Complex.mul_re]

theorem integrable_phase_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : Plane → E} (hu : Integrable u) (ξ : Plane) :
    Integrable (fun x => phase x ξ • u x) := by
  have hc : Continuous (fun x => phase x ξ) := by unfold phase; fun_prop
  refine hu.norm.mono' (hc.aestronglyMeasurable.smul hu.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_smul,phase_norm_one,one_mul]

theorem phase_shift (ξ η : Plane) (g : Plane → ℂ) :
    𝓕 (fun x => phase x ξ * g x) η = 𝓕 g (η+turn⁻¹ • ξ) := by
  rw [Real.fourier_eq',Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with x
  simp only [smul_eq_mul,phase,inner_add_right,real_inner_smul_right]
  rw [← mul_assoc,← Complex.exp_add]
  congr 2
  push_cast
  unfold turn
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] <;> ring

/-- The absence of Fourier support above 4B/h is a consequence of the
individual 2B/h cutoffs on the two physical fields. -/
theorem lowColumn_product (hh : 0 < h) (hf : LowColumn f h B)
    (hg : LowColumn g h B) (ξ : Plane) (hξ : 4*B < ‖h • ξ‖) :
    (∫ x, phase x ξ * (f x * g x)) = 0 := by
  have hi := lowColumn_integrable hh hf
  have hf' : Integrable (𝓕⁻ f) := by
    have he : 𝓕⁻ f = (fun t => 𝓕 f (-t)) := by
      funext t
      rw [Real.fourierInv_eq_fourier_neg]
    rw [he]
    exact hi.comp_neg
  let G := fun x => phase x ξ * g x
  have hg' : Integrable G := integrable_phase_mul hg.2.1 ξ
  have hflip : (innerₗ Plane).flip = innerₗ Plane := by
    ext x y
    exact real_inner_comm x y
  have hs : (∫ x, 𝓕 (𝓕⁻ f) x * G x) = ∫ η, 𝓕⁻ f η * 𝓕 G η := by
    have he := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ Plane) Real.continuous_fourierChar continuous_inner hf' hg'
    rw [hflip] at he
    exact he
  rw [hf.1.fourier_fourierInv_eq hf.2.1 hi] at hs
  calc
    _ = ∫ x, f x * G x := by
      apply integral_congr_ae
      filter_upwards with x
      unfold G
      ring
    _ = _ := hs
    _ = 0 := by
      refine Eq.trans (b := ∫ _ : Plane, (0:ℂ)) (integral_congr_ae ?_) (by simp)
      filter_upwards with η
      rw [Real.fourierInv_eq_fourier_neg]
      by_cases ht : 2*B < ‖(turn*h) • (-η)‖
      · rw [hf.2.2 _ ht,zero_mul]
      have hu : 2*B < ‖(turn*h) • (η + turn⁻¹ • ξ)‖ := by
        have ha : (turn*h) • (η + turn⁻¹ • ξ) + (turn*h) • (-η) = h • ξ := by
          rw [← smul_add,show η + turn⁻¹ • ξ + -η = turn⁻¹ • ξ by abel,smul_smul,
            show turn*h*turn⁻¹ = h by have := turn_pos; field_simp <;> ring]
        have hl := norm_add_le ((turn*h) • (η + turn⁻¹ • ξ)) ((turn*h) • (-η))
        rw [ha] at hl
        linarith
      unfold G
      rw [phase_shift,hg.2.2 _ hu,mul_zero]

theorem tensor_spectrum (hh : 0 < h) (hr : LowRows r h B) (hs : LowRows s h B)
    (ξ : Plane) (hξ : 4*B < ‖h • ξ‖) :
    (∫ x, phase x ξ • tensorVector (r x) (s x)) = 0 := by
  let T := fun x => phase x ξ • tensorVector (r x) (s x)
  have hi : Integrable T := integrable_phase_mul (contraction_integrable hr.1 hs.1 false) ξ
  let w := ∫ x, T x
  have hw (z : TwoAngles) : inner ℂ z w = ∫ x, inner ℂ z (T x) :=
    (((innerSL ℂ z).restrictScalars ℝ).integral_comp_comm hi).symm
  have hz (a b : CircleL2) : inner ℂ (tensorVector a b) w = 0 := by
    rw [hw]
    simp only [T,inner_smul_right,tensor_inner]
    exact lowColumn_product hh (hr.2 a) (hs.2 b) ξ hξ
  change w = 0
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [hw]
  have he (x : Plane) : inner ℂ w (T x) = 0 := by
    rw [← inner_conj_symm]
    simp only [T,inner_smul_left,hz,mul_zero,map_zero]
  simp only [he,integral_zero]

theorem low_rowTest_signal (hh : 0 < h) (hr : LowRows r h B)
    (hs : LowRows s h B) {C : ℝ} (hb : ∀ x, ‖s x‖ ≤ C) (z : TwoAngles) :
    ∃ u : Signal, (u : Plane → ℂ) =ᵐ[volume] rowTest false z r s ∧
      ∀ᵐ ξ ∂(volume : Measure Plane), 4*B < ‖h • ξ‖ → ang u ξ = 0 := by
  have hi := rowTest_integrable hr.1 hs.1 false z
  have hc := (norm_nonneg _).trans (hb 0)
  have hu : MemLp (rowTest false z r s) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable]
    refine (hr.1.2.const_mul ((‖z‖*C)^2)).mono_nonneg
      (hi.aestronglyMeasurable.norm.pow 2) (Eventually.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards with x
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    refine (norm_inner_le_norm _ _).trans ?_
    rw [ordered_norm,mul_assoc,mul_comm C]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _))
      (norm_nonneg _)
  let u : Signal := hu.toLp _
  have he : (u : Plane → ℂ) =ᵐ[volume] rowTest false z r s := hu.coeFn_toLp
  refine ⟨u,he,?_⟩
  filter_upwards [angular_integral u hi he] with ξ hξ
  intro ht
  have h₁ : Integrable (fun x => phase x ξ • tensorVector (r x) (s x)) :=
    integrable_phase_mul (contraction_integrable hr.1 hs.1 false) ξ
  have h₂ := ((innerSL ℂ z).restrictScalars ℝ).integral_comp_comm h₁
  symm at h₂
  change inner ℂ z (∫ x, phase x ξ • tensorVector (r x) (s x)) =
    ∫ x, inner ℂ z (phase x ξ • tensorVector (r x) (s x)) at h₂
  rw [tensor_spectrum hh hr hs ξ ht,inner_zero_right] at h₂
  simp only [inner_smul_right] at h₂
  rw [hξ]
  change turn⁻¹ • (∫ x, phase x ξ * inner ℂ z (tensorVector (r x) (s x))) = _
  rw [← h₂,smul_zero]

end Helmholtz.Nontrapping.ShellGain
end
