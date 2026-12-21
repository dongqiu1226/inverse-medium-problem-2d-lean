import ScEnergyEnvelope

/-!
Lemma 4.3 to equation (twotimes). Use M+1 orders for the
single-density residual. The compact-time Fourier integral
costs h⁻³, while the product has the prefactor h².
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open ContinuousLinearMap


def timeCap (T A C : ℝ) := (volume (Icc (-T) T)).toReal * A * C / (2*Real.pi)

def cutDensity (a b h : ℝ) (χ : ℝ → ℝ) (R U : ResolvingRows)
    (x y : Plane) (E : ℝ) :=
  (Icc (a^2) (b^2)).indicator
    (fun e ↦ (χ e:ℂ)*densityPair h (R e x) (U e y)) E

def windowLoss (a b h M A : ℝ) (χ «ω» : ℝ → ℝ) (R U : ResolvingRows)
    (W : Kernel) : Prop :=
  (∀ E ∈ Icc (a^2) (b^2), ∀ x y, ‖(χ E:ℂ)*densityPair h (R E x) (U E y) -
      timeKernel h «ω» W E x y‖ ≤ A*h^(M+1)) ∧
  ∀ E ∉ Icc (a^2) (b^2), ∀ x y, ‖timeKernel h «ω» W E x y‖ ≤
    A*h^(M+1)*(1+|E|)^(-2:ℝ)

variable {a b h T M A C D : ℝ} {«ω» χ : ℝ → ℝ} {R U : ResolvingRows} {W : Kernel}

theorem time_cap_nn (T : ℝ) (ha : 0 ≤ A) (hc : 0 ≤ C) : 0 ≤ timeCap T A C := by
  unfold timeCap
  positivity

theorem time_integral_cap (hh : 0 < h) (hd : 0 ≤ D) (hc : 0 ≤ C)
    (hw : joint W) (hω : Continuous «ω») (hs : ∀ t ∉ Icc (-T) T, «ω» t = 0)
    (ha : ∀ t ∈ Icc (-T) T, |«ω» t| ≤ D)
    (hb : ∀ t ∈ Icc (-T) T, ∀ x y, ‖W t x y‖ ≤ C*(h⁻¹)^2)
    (x y : Plane) (E : ℝ) :
    ‖timeKernel h «ω» W E x y‖ ≤ timeCap T D C*(h⁻¹)^3 := by
  have h0 : (∫ t, timeIntegrand h «ω» W E x y t) =
      ∫ t in Icc (-T) T, timeIntegrand h «ω» W E x y t := by
    rw [← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t ∈ Icc (-T) T
    · rw [indicator_of_mem ht]
    · simp [indicator_of_notMem ht,timeIntegrand,hs _ ht]
  have hi : IntegrableOn (timeIntegrand h «ω» W E x y) (Icc (-T) T) := by
    unfold joint at hw
    have h1 : Continuous (fun t ↦ W t x y) :=
      hw.comp (continuous_id.prodMk (show Continuous (fun _ : ℝ ↦ (x,y))
        from continuous_const))
    refine ContinuousOn.integrableOn_compact isCompact_Icc (Continuous.continuousOn ?_)
    unfold timeIntegrand
    fun_prop
  have hi' : IntegrableOn (fun _ : ℝ ↦ D*(C*(h⁻¹)^2)) (Icc (-T) T) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  change ‖((2*Real.pi*h:ℝ):ℂ)⁻¹ * ∫ t, timeIntegrand h «ω» W E x y t‖ ≤ _
  rw [h0,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2*Real.pi*h)]
  have hs' : (∫ t in Icc (-T) T, ‖timeIntegrand h «ω» W E x y t‖) ≤
      ∫ _ : ℝ in Icc (-T) T, D*(C*(h⁻¹)^2) := by
    apply integral_mono_ae hi.norm hi'
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hunit : ‖Complex.exp (((t*E/h:ℝ):ℂ)*Complex.I)‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    rw [timeIntegrand,norm_mul,norm_mul,hunit,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (ha _ ht) (hb _ ht x y) (norm_nonneg _) hd
  refine (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans hs')
    (by positivity : 0 ≤ (2*Real.pi*h)⁻¹)).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul]
  unfold timeCap
  rw [Measure.real]
  field_simp [Real.pi_ne_zero,hh.ne'] <;> ring


theorem window_error (ha : 0 ≤ A) (hh : 0 < h) (he : windowLoss a b h M A χ «ω» R U W)
    (x y : Plane) (E : ℝ) :
    ‖cutDensity a b h χ R U x y E - timeKernel h «ω» W E x y‖ ≤ A*h^(M+1) ∧
    ‖cutDensity a b h χ R U x y E - timeKernel h «ω» W E x y‖ ≤
      A*h^(M+1)*energyEnvelope a b E := by
  have hx : 0 ≤ A*h^(M+1) := by positivity
  obtain ⟨h1,h2⟩ := energy_envelope_lower a b E
  by_cases hi : E ∈ Icc (a^2) (b^2)
  · rw [cutDensity,indicator_of_mem hi]
    have h := he.1 E hi x y
    exact ⟨h,h.trans (le_mul_of_one_le_right hx (h2 hi))⟩
  rw [cutDensity,indicator_of_notMem hi,zero_sub,norm_neg]
  have h := he.2 E hi x y
  have hu : (1+|E|)^(-2:ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (abs_nonneg _)) (by norm_num)
  exact ⟨h.trans (mul_le_of_le_one_right hx hu),h.trans (mul_le_mul_of_nonneg_left h1 hx)⟩

theorem cut_product_loss {u v p q : ℂ} (hh : 0 < h) (hu : h ≤ 1)
    (hm : 0 ≤ M) (ha : 0 ≤ A) (hc : 0 ≤ C) {w : ℝ} (hw : 0 ≤ w)
    (hp : ‖p‖ ≤ C*(h⁻¹)^3) (hq : ‖q‖ ≤ C*(h⁻¹)^3)
    (h1 : ‖u-p‖ ≤ A*h^(M+1) ∧ ‖u-p‖ ≤ A*h^(M+1)*w)
    (h2 : ‖v-q‖ ≤ A*h^(M+1) ∧ ‖v-q‖ ≤ A*h^(M+1)*w) :
    h^2*‖u*v-p*q‖ ≤ (A*(2*C+A)*h^M)*w := by
  have hs : h^(M+1) ≤ (h⁻¹)^3 :=
    (Real.rpow_le_one hh.le hu (by linarith)).trans
      (one_le_pow₀ (by rw [← one_div]; exact (le_div_iff₀ hh).mpr (by simpa using hu)))
  have h3 : ‖u‖ ≤ (A+C)*(h⁻¹)^3 := by
    rw [add_mul]
    have h := norm_add_le (u-p) p
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add (h1.1.trans (mul_le_mul_of_nonneg_left hs ha)) hp)
  have h4 : ‖u*v-p*q‖ ≤ ‖u‖*‖v-q‖ + ‖u-p‖*‖q‖ := by
    rw [← norm_mul,← norm_mul,show u*v-p*q = u*(v-q)+(u-p)*q by ring]
    exact norm_add_le _ _
  refine (mul_le_mul_of_nonneg_left (h4.trans (add_le_add
    (mul_le_mul h3 h2.2 (norm_nonneg _) (by positivity))
    (mul_le_mul h1.2 hq (norm_nonneg _) (by positivity)))) (sq_nonneg _)).trans_eq ?_
  rw [Real.rpow_add hh,Real.rpow_one]
  field_simp [hh.ne'] <;> ring

#print axioms time_cap_nn
#print axioms time_integral_cap
#print axioms window_error
#print axioms cut_product_loss

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
