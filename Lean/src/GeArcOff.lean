import GeArcPhysical

/-!
Lemma 5.6, lines 1772–1774. Classification C.
One integration by parts away from the stationary set. The amplitude
may be complex. The interval endpoints are retained as hypotheses.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

abbrev ZAmp := ℝ → ℂ

def FirstZ (f g : ZAmp) (a b : ℝ) :=
  (∀ x ∈ Icc a b, HasDerivAt f (g x) x) ∧ ContinuousOn g (Icc a b)

def modulation (κ : ℝ) (φ : Scalar) (t : ℝ) :=
  Complex.exp (rate κ * (φ t:ℂ))

def modulated (κ a b : ℝ) (φ : Scalar) (f : ZAmp) :=
  ∫ t in a..b, modulation κ φ t * f t

def shift (f g : ZAmp) (u w : Scalar) (t : ℝ) :=
  g t * (u t:ℂ) + f t * (w t:ℂ)

variable {a b κ : ℝ} {φ v u w : Scalar} {f g : ZAmp}

theorem modulation_norm (κ : ℝ) (φ : Scalar) (t : ℝ) :
    ‖modulation κ φ t‖ = 1 := by
  have he : rate κ * (φ t:ℂ) = ((κ*φ t:ℝ):ℂ)*Complex.I := by
    unfold rate
    push_cast
    ring
  rw [modulation,he]
  simp [Complex.norm_exp]

theorem modulation_diff (κ : ℝ) {t : ℝ} (h : HasDerivAt φ (v t) t) :
    HasDerivAt (modulation κ φ) (rate κ * (modulation κ φ t * (v t:ℂ))) t := by
  have hh := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h).const_mul (rate κ)
  have he := ((Complex.hasDerivAt_exp (rate κ * (φ t:ℂ))).hasFDerivAt.restrictScalars ℝ)
    |>.comp_hasDerivAt t hh
  unfold modulation
  refine he.congr_deriv ?_
  change (rate κ * (v t:ℂ)) * Complex.exp (rate κ * (φ t:ℂ)) = _
  ring

theorem FirstZ.cont (hf : FirstZ f g a b) : ContinuousOn f (Icc a b) :=
  fun x hx ↦ (hf.1 x hx).continuousAt.continuousWithinAt

theorem modulated_mem (hab : a ≤ b) (κ : ℝ) (hp : First φ v a b)
    (hf : ContinuousOn f (Icc a b)) :
    IntervalIntegrable (fun t ↦ modulation κ φ t * f t) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact (show ContinuousOn (modulation κ φ) (Icc a b) from
    fun x hx ↦ (modulation_diff κ (hp.1 x hx)).continuousAt.continuousWithinAt).mul hf

theorem shift_cont (hf : FirstZ f g a b) (hu : First u w a b) :
    ContinuousOn (shift f g u w) (Icc a b) :=
  (hf.2.mul (Complex.continuous_ofReal.comp_continuousOn hu.cont)).add
    (hf.cont.mul (Complex.continuous_ofReal.comp_continuousOn hu.2))

theorem off_parts (hab : a ≤ b) (κ : ℝ) (hp : First φ v a b)
    (hf : FirstZ f g a b) (hu : First u w a b)
    (hi : ∀ t ∈ Icc a b, v t*u t = 1) (he : f a = 0 ∧ f b = 0) :
    rate κ * modulated κ a b φ f = -modulated κ a b φ (shift f g u w) := by
  let F := fun t ↦ modulation κ φ t * (f t * (u t:ℂ))
  let G := fun t ↦ rate κ * (modulation κ φ t * f t) +
    modulation κ φ t * shift f g u w t
  have hd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt F (G t) t := by
    have hh := (hf.1 t ht).mul (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hu.1 t ht))
    have hx := (modulation_diff κ (hp.1 t ht)).mul hh
    have hi' : (v t:ℂ)*(u t:ℂ) = 1 := by exact_mod_cast hi t ht
    unfold F G shift
    refine hx.congr_deriv ?_
    simp only [Pi.mul_apply,Function.comp_apply,Complex.ofRealCLM_apply]
    linear_combination rate κ * modulation κ φ t * f t * hi'
  have h₁ := (modulated_mem hab κ hp hf.cont).const_mul (rate κ)
  have h₂ := modulated_mem hab κ hp (shift_cont hf hu)
  have hh : (∫ t in a..b, G t) = F b - F a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (h₁.add h₂)
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact hd t ht
  unfold G F at hh
  rw [intervalIntegral.integral_add h₁ h₂,intervalIntegral.integral_const_mul,
    he.1,he.2] at hh
  exact eq_neg_of_add_eq_zero_left (by simpa only [modulated,zero_mul,mul_zero,sub_zero] using hh)

#print axioms modulation_norm
#print axioms modulation_diff
#print axioms FirstZ.cont
#print axioms modulated_mem
#print axioms shift_cont
#print axioms off_parts
end Helmholtz.Simple.FiniteMorse.RealArc
end
