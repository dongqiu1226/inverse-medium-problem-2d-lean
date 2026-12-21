import Helmholtz.P1S6Envelope

/-! Section 6. Ellipticity of the Fourier pencil on outer vertical strips,
including one transverse derivative. No boundary terms are dropped. -/
noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

variable {f : ℝ → ℝ} {q ξ X : ℝ}

def Elliptic (q ξ X : ℝ) (s : Set ℝ) :=
  ∀ y ∈ s, X ≤ ξ^2 - q*(q+1)*index y

theorem real_outer_form (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (he : Elliptic q ξ X (Function.support f)) :
    pair (deriv f) (deriv f) + X * pair f f ≤ pair (shifted q ξ f) f := by
  have h := Decays.of_compact hf hc
  have hd := Decays.of_compact (derivative_smooth hf) hc.deriv
  have hd₂ := Decays.of_compact (derivative_smooth hd.smooth) hc.deriv.deriv
  have hi : pair f (deriv (deriv f)) = -pair (deriv f) (deriv f) :=
    integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun x _ => (hf.differentiable (by simp) x).hasDerivAt)
      (fun x _ => (hd.smooth.differentiable (by simp) x).hasDerivAt)
      (h.mul hd₂).integrable (hd.mul hd).integrable (h.mul hd).integrable
  have hs : ContDiff ℝ ∞ index := by
    unfold index
    exact contDiff_const.div (Real.contDiff_cosh.pow 2)
      (fun y => pow_ne_zero _ (Real.cosh_pos _).ne')
  let v := fun y => (ξ^2-q*(q+1)*index y)*f y
  have hv : Decays v := Decays.of_compact
    ((contDiff_const.sub (contDiff_const.mul hs)).mul hf) hc.mul_left
  have hm : X * pair f f ≤ pair f v := by
    unfold pair
    rw [← integral_const_mul]
    refine integral_mono ((h.mul h).integrable.const_mul X) (h.mul hv).integrable (fun y => ?_)
    by_cases hy : f y = 0
    · simp [hy]
    have hh := mul_le_mul_of_nonneg_right (he y hy) (mul_self_nonneg (f y))
    unfold v
    linarith
  have hv' : shifted q ξ f = fun y => v y - deriv (deriv f) y := by
    funext y
    unfold v shifted transverse
    ring
  rw [hv',pair_symm (fun y => v y - deriv (deriv f) y) f,pair_sub h hv hd₂,hi]
  linarith

theorem real_outer (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hX : 0 ≤ X)
    (he : Elliptic q ξ X (Function.support f)) :
    X*(pair (deriv f) (deriv f) + X * pair f f) ≤ pair (shifted q ξ f) (shifted q ξ f) := by
  have hh := Strong.of_compact q hf hc
  have hp := pair_nonneg (fun y => shifted q ξ f y - X*f y)
  rw [pair_square (hh.shifted_decay ξ) hh.toDecays,pair_symm f (shifted q ξ f)] at hp
  have hm := mul_le_mul_of_nonneg_left (real_outer_form hf hc he) hX
  linarith [mul_nonneg hX (pair_nonneg (deriv f))]

def energy (X : ℝ) (u : ℝ → ℂ) := mass (deriv u) + X * mass u

theorem Test.outer {u : ℝ → ℂ} (hu : Test u) (hX : 0 ≤ X)
    (he : Elliptic q ξ X (Function.support u)) :
    X * energy X u ≤ mass (op q ξ u) := by
  have hℓ (ℓ : ℂ →L[ℝ] ℝ) :
      X*(pair (ℓ ∘ deriv u) (ℓ ∘ deriv u) + X*pair (ℓ ∘ u) (ℓ ∘ u)) ≤
        pair (ℓ ∘ op q ξ u) (ℓ ∘ op q ξ u) := by
    rw [← hu.d_comp ℓ,hu.op_comp]
    refine real_outer (ℓ.contDiff.comp hu.smooth)
      (hu.compact.comp_left (map_zero ℓ)) hX (fun y hy => he y ?_)
    intro hn
    exact hy (by simp [hn])
  rw [energy,hu.d.mass_split,hu.mass_split,(hu.pencil q ξ).mass_split]
  have hr := hℓ Complex.reCLM
  have hi := hℓ Complex.imCLM
  simpa only [show ⇑Complex.reCLM = Complex.re by rfl,
    show ⇑Complex.imCLM = Complex.im by rfl,mul_add,add_assoc,add_comm,add_left_comm]
    using add_le_add hr hi

#print axioms real_outer_form
#print axioms real_outer
#print axioms Test.outer
end Helmholtz.Instability.P1Strip
