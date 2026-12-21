import ScTimeCost

/-!
Lemmas 4.6–4.8, lines 950–960. Deduce the actual
two-time remainder from the two separate scalar density
approximations in Lemma 4.3. This contains no hypothesis
about their product.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open ContinuousLinearMap


variable {a b h T M A C D : ℝ} {«ω» χ : ℝ → ℝ} {R U : FieldPair} {W V : Kernel}

def twoLoss (a b A C : ℝ) :=
  A*(2*C+A)*(∫ E, energyEnvelope a b E)

theorem two_loss_nn (a b : ℝ) (ha : 0 ≤ A) (hc : 0 ≤ C) : 0 ≤ twoLoss a b A C :=
  mul_nonneg (by positivity) (integral_nonneg (energy_envelope_nn a b))

def doubled (h : ℝ) (χ : ℝ → ℝ) (R U : FieldPair) (x y : Plane) (E : ℝ) :=
  (χ E:ℂ)^2 * densityPair h (R.1 E x) (U.1 E y) * densityPair h (R.2 E x) (U.2 E y)

theorem doubled_continuous (hh : 0 < h)
    (hr : Continuous (bandProfile χ R)) (hu : Continuous (bandProfile χ U))
    (x y : Plane) : Continuous (doubled h χ R U x y) := by
  have h1 : Continuous (fun E ↦ bandProfile χ R (x,E)) := by fun_prop
  have h2 : Continuous (fun E ↦ bandProfile χ U (y,E)) := by fun_prop
  have h3 : doubled h χ R U x y = fun E ↦ ((gramScale h:ℂ)*(h:ℂ)^2)⁻¹ *
      inner ℂ (bandProfile χ R (x,E)) (bandProfile χ U (y,E)) := by
    funext E
    rw [profile_inner hh,← mul_assoc (gramScale h:ℂ),inv_mul_cancel_left₀
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (scale_pos hh).ne')
        (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hh.ne')))]
    rfl
  rw [h3]
  exact continuous_const.mul (h1.inner h2)

theorem doubled_cut (a b h : ℝ) (χ : ℝ → ℝ) (R U : FieldPair) (x y : Plane) (E : ℝ) :
    (Icc (a^2) (b^2)).indicator (doubled h χ R U x y) E =
      cutDensity a b h χ R.1 U.1 x y E * cutDensity a b h χ R.2 U.2 x y E := by
  by_cases hE : E ∈ Icc (a^2) (b^2)
  · simp only [cutDensity,indicator_of_mem hE,doubled]
    ring
  simp [cutDensity,hE]

theorem two_times (pair : BilinearPlancherel)
    (hh : 0 < h) (hu : h ≤ 1) (hm : 0 ≤ M) (ha : 0 ≤ A) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hR : Continuous (bandProfile χ R)) (hU : Continuous (bandProfile χ U))
    (hw : joint W) (hv : joint V) (hω : Continuous «ω»)
    (hs : ∀ t ∉ Icc (-T) T, «ω» t = 0) (he : ∀ t, «ω» (-t) = «ω» t)
    (hcap : ∀ t ∈ Icc (-T) T, |«ω» t| ≤ D)
    (hW : ∀ t ∈ Icc (-T) T, ∀ x y, ‖W t x y‖ ≤ C*(h⁻¹)^2)
    (hV : ∀ t ∈ Icc (-T) T, ∀ x y, ‖V t x y‖ ≤ C*(h⁻¹)^2)
    (h₁ : windowLoss a b h M A χ «ω» R.1 U.1 W)
    (h₂ : windowLoss a b h M A χ «ω» R.2 U.2 V) (x y : Plane) :
    ‖productKernel a b h χ R U x y - piece h T (wholeWeight «ω») W V x y‖ ≤
      twoLoss a b A (timeCap T D C)*h^M := by
  let F := (Icc (a^2) (b^2)).indicator (doubled h χ R U x y)
  let G := fun E ↦ timeKernel h «ω» W E x y * timeKernel h «ω» V E x y
  let B := timeCap T D C
  have hB : 0 ≤ B := time_cap_nn _ hd hc
  have hi : Integrable F := (integrable_indicator_iff measurableSet_Icc).mpr
    ((doubled_continuous hh hR hU x y).continuousOn.integrableOn_compact isCompact_Icc)
  obtain ⟨hj,heq⟩ := time_pair_product pair hh hw hv hω hs he x y
  have hl : productKernel a b h χ R U x y = (h:ℂ)^2 * ∫ E, F E := by
    unfold F
    rw [integral_indicator measurableSet_Icc]
    rfl
  rw [hl,← heq,← mul_sub,← integral_sub hi hj,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hh]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (sq_nonneg _)).trans ?_
  rw [← integral_const_mul]
  have hu' := (energy_envelope_integrable a b).const_mul (A*(2*B+A)*h^M)
  calc
    _ ≤ ∫ E, (A*(2*B+A)*h^M)*energyEnvelope a b E := by
      apply integral_mono_ae ((hi.sub hj).norm.const_mul _) hu'
      filter_upwards with E
      change h^2*‖F E - G E‖ ≤ _
      rw [show F E = _ from doubled_cut a b h χ R U x y E]
      exact cut_product_loss hh hu hm ha hB (energy_envelope_nn a b E)
        (time_integral_cap hh hd hc hw hω hs hcap hW x y E)
        (time_integral_cap hh hd hc hv hω hs hcap hV x y E)
        (window_error ha hh h₁ x y E) (window_error ha hh h₂ x y E)
    _ = _ := by rw [integral_const_mul,twoLoss]; unfold B; ring

#print axioms two_loss_nn
#print axioms doubled_continuous
#print axioms doubled_cut
#print axioms two_times

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
