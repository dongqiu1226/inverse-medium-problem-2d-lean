import Helmholtz.P1S6Complex

/-! Section 6. The complex Helmholtz pencil on a horizontal Fourier slice. -/
noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

def op (q ξ : ℝ) (u : ℝ → ℂ) (y : ℝ) :=
  -deriv (deriv u) y + ((ξ^2 - q*(q+1)*index y:ℝ):ℂ) * u y

variable {u : ℝ → ℂ} {q ξ : ℝ} {m : ℕ}

theorem Test.d (hu : Test u) : Test (deriv u) :=
  ⟨ContDiff.iterate_deriv 1 hu.smooth,hu.compact.deriv⟩

theorem Test.pencil (hu : Test u) (q ξ : ℝ) : Test (op q ξ u) := by
  have hs : ContDiff ℝ ∞ index := by
    unfold index
    exact contDiff_const.div (Real.contDiff_cosh.pow 2) (fun y => pow_ne_zero _ (Real.cosh_pos _).ne')
  have hv : ContDiff ℝ ∞ (fun y => ((ξ^2-q*(q+1)*index y:ℝ):ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (contDiff_const.mul hs))
  exact ⟨hu.d.d.smooth.neg.add (hv.mul hu.smooth),hu.d.d.compact.neg.add hu.compact.mul_left⟩

theorem Test.d_comp (hu : Test u) (ℓ : ℂ →L[ℝ] ℝ) :
    deriv (ℓ ∘ u) = ℓ ∘ deriv u :=
  funext (fun y => (ℓ.hasFDerivAt.comp_hasDerivAt y
    (hu.smooth.differentiable (by simp) y).hasDerivAt).deriv)

theorem Test.op_comp (hu : Test u) (q ξ : ℝ) (ℓ : ℂ →L[ℝ] ℝ) :
    ℓ ∘ op q ξ u = shifted q ξ (ℓ ∘ u) := by
  funext y
  rw [shifted,transverse,hu.d_comp ℓ,hu.d.d_comp ℓ,Function.comp_apply,op,
    ← Complex.real_smul, map_add,map_neg,map_smul,smul_eq_mul]
  simp only [Function.comp_apply]
  ring

theorem Test.tail_bound (hu : Test u) (hm : (m:ℝ) ≤ q) (hξ : q-m ≤ |ξ|) :
    (ξ^2-(q-m)^2)^2 * tail q m u ≤ mass (op q ξ u) := by
  have hr := (hu.re q).residual_bound hm hξ
  have hi := (hu.im q).residual_bound hm hξ
  rw [(hu.pencil q ξ).mass_split]
  have hre : Complex.re ∘ op q ξ u = shifted q ξ (Complex.re ∘ u) :=
    hu.op_comp q ξ Complex.reCLM
  have him : Complex.im ∘ op q ξ u = shifted q ξ (Complex.im ∘ u) :=
    hu.op_comp q ξ Complex.imCLM
  rw [hre,him,tail,mul_add]
  exact add_le_add hr hi

#print axioms Test.d
#print axioms Test.pencil
#print axioms Test.d_comp
#print axioms Test.op_comp
#print axioms Test.tail_bound
end Helmholtz.Instability.P1Strip
