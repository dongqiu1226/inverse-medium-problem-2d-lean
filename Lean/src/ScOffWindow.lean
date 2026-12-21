import ScTimeParts
import ScPairedKernel

/-!
Lemma 4.3, lines 910–914 and 944. Transfer the time integration
identity to actual packet matrix coefficients and then to
the localized kernel. The two endpoint row costs are explicit.
The output exponent M can be any positive real.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Φ : Coordinates μ} {p : Ω → ℝ} {Λ h E T κ : ℝ}
variable {Q R : Op} {U : ℝ → Op} {«ω» : ℝ → ℝ} {f : Signal}

theorem real_damping (h E t : ℝ) :
    damp 1 h E 0 t = Complex.exp (((t*E/h:ℝ):ℂ) * Complex.I) := by
  unfold damp rate pole
  apply congrArg Complex.exp
  push_cast
  ring

theorem jump_rate (hh : 0 < h) :
    jumpFactor * (-rate 1 h) = ((2*Real.pi*h:ℝ):ℂ)⁻¹ := by
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hf : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  unfold jumpFactor rate
  push_cast
  field_simp [Complex.I_ne_zero]

theorem kernel_time_pair (ev : ∀ t, Mult Φ (phase p (1*t) h) (U t))
    (clip : Mult Φ (clipped p Λ) Q) (hΛ : 0 ≤ Λ)
    (hf : InBand Φ p Λ f) (hw : ContDiff ℝ 1 «ω») (hh : 0 < h) (ht : 0 ≤ T)
    (hs : ∀ t, t ∉ Ioc (-T) T → «ω» t = 0)
    (g : Signal) {W : Kernel} {x y : Plane}
    (hW : ∀ t, W t x y = inner ℂ g (U t f)) (E : ℝ) :
    timeKernel h «ω» W E x y = jumpFactor * inner ℂ g (fullDrive U h E T «ω» f) := by
  have hT : -T ≤ T := by linarith
  have hi := ((cut_continuous ev clip hΛ hf hw E).1.intervalIntegrable (μ := volume) (-T) T).1
  have he := ((innerSL ℂ g).restrictScalars ℝ).integral_comp_comm hi
  symm at he
  change inner ℂ g (∫ t in Ioc (-T) T, cutDrive U h E «ω» f t) =
    ∫ t in Ioc (-T) T, inner ℂ g (cutDrive U h E «ω» f t) at he
  have hzero (t : ℝ) (ho : t ∉ Ioc (-T) T) : timeIntegrand h «ω» W E x y t = 0 := by
    simp [timeIntegrand,hs t ho]
  have hlim : (∫ t in Ioc (-T) T, timeIntegrand h «ω» W E x y t) =
      ∫ t, timeIntegrand h «ω» W E x y t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hzero
  change ((2*Real.pi*h:ℝ):ℂ)⁻¹ * (∫ t, timeIntegrand h «ω» W E x y t) = _
  rw [fullDrive,intervalIntegral.integral_of_le hT,he,← hlim,← jump_rate hh,
    mul_assoc,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [timeIntegrand,hW,cutDrive,drive,wave,inner_smul_right,
    inner_smul_right,inner_smul_right,real_damping]
  ring

def offCost (n : ℕ) (κ T : ℝ) («ω» : ℝ → ℝ) (D F : ℝ) :=
  timeCost T (timeJet n «ω») * (κ⁻¹)^n * D * F

theorem off_cost_nonneg (n : ℕ) (hk : 0 < κ) (ht : 0 ≤ T)
    («ω» : ℝ → ℝ) {D F : ℝ} (hd : 0 ≤ D) (hf : 0 ≤ F) :
    0 ≤ offCost n κ T «ω» D F := by
  have hx := time_cost_nonneg ht (timeJet n «ω»)
  unfold offCost
  positivity


theorem off_cost_scale {D F M : ℝ} {n : ℕ}
    (hk : 0 < κ) (ht : 0 ≤ T) («ω» : ℝ → ℝ) (hd : 0 ≤ D) (hf : 0 ≤ F)
    (hh : 0 < h) (hu : h ≤ 1) (hn : M+3 ≤ (n:ℝ)) (E : ℝ) :
    D*h⁻¹ * (timeCost T (timeJet n «ω») * h⁻¹ *
      (h*(κ*(1+|E|))⁻¹)^n * (F*h⁻¹)) ≤
      offCost n κ T «ω» D F * h^M * (1+|E|)^(-M) := by
  have hc := off_cost_nonneg n hk ht «ω» hd hf
  have hp : 0 < 1+|E| := by positivity
  have h₁ : h^n ≤ h^M * h^3 := by
    have ha := Real.rpow_le_rpow_of_exponent_ge hh hu hn
    rw [Real.rpow_natCast,Real.rpow_add hh] at ha
    simpa only [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] using ha
  have h₂ : ((1+|E|)^n)⁻¹ ≤ (1+|E|)^(-M) := by
    rw [← Real.rpow_natCast,← Real.rpow_neg hp.le]
    exact Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_right (abs_nonneg _)) (by linarith)
  calc
    _ = offCost n κ T «ω» D F * (h^n / h^3) * ((1+|E|)^n)⁻¹ := by
      unfold offCost
      simp only [mul_pow,mul_inv,inv_pow,div_eq_mul_inv]
      ring
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity : 0 < h^3)).mpr h₁) hc)
      h₂ (by positivity) (by positivity)

theorem off_window_bound
    (ev : ∀ t, Mult Φ (phase p (1*t) h) (U t))
    (clip : Mult Φ (clipped p Λ) Q) (hΛ : 0 ≤ Λ)
    (hr : Mult Φ (gapInverse p E κ) R) (hk : 0 < κ)
    (hn : ‖R‖ ≤ (κ*(1+|E|))⁻¹)
    (hf : Away Φ p Λ E κ f) (hw : ContDiff ℝ ∞ «ω»)
    (hh : 0 < h) (hu : h ≤ 1) (ht : 0 ≤ T)
    (hm : VanishesAt «ω» (-T)) (hp : VanishesAt «ω» T)
    (hs : ∀ t, t ∉ Ioc (-T) T → «ω» t = 0)
    {g : Signal} {W : Kernel} {x y : Plane}
    (hW : ∀ t, W t x y = inner ℂ g (U t f))
    {D F M : ℝ} (hd : 0 ≤ D) (hF : 0 ≤ F)
    (hg : ‖g‖ ≤ D*h⁻¹) (hv : ‖f‖ ≤ F*h⁻¹)
    {n : ℕ} (hN : M+3 ≤ (n:ℝ)) :
    ‖timeKernel h «ω» W E x y‖ ≤ offCost n κ T «ω» D F * h^M * (1+|E|)^(-M) := by
  have hx := off_drive ev clip hΛ hr hk hn hf hw hh ht hm hp n
  have hp' := time_cost_nonneg ht (timeJet n «ω»)
  rw [kernel_time_pair ev clip hΛ hf.1 (hw.of_le (by simp)) hh ht hs g hW,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) jump_bound).trans ?_
  refine (norm_inner_le_norm _ _).trans ?_
  exact (mul_le_mul hg (hx.trans (mul_le_mul_of_nonneg_left hv (by positivity)))
    (norm_nonneg _) (by positivity)).trans (off_cost_scale hk ht «ω» hd hF hh hu hN E)

#print axioms real_damping
#print axioms jump_rate
#print axioms kernel_time_pair
#print axioms off_cost_nonneg
#print axioms off_cost_scale
#print axioms off_window_bound

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
