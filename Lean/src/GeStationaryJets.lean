import GeStationaryPositive

/-!
Lemma 5.7, lines 1878–1885. Classification C.
Uniform Cʳ bounds on the arclength line. The recursion includes
continuity of the last derivative, without estimating one more
derivative. It is used at r = 3 and r = 1.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Controlled : ℕ → ℝ → (ℝ → E) → Prop
  | 0,A,f => Continuous f ∧ ∀ t, ‖f t‖ ≤ A
  | r+1,A,f => Differentiable ℝ f ∧ Controlled r A f ∧ Controlled r A (deriv f)

variable {f g : ℝ → E} {r : ℕ} {A B : ℝ}

theorem Controlled.down (h : Controlled (r+1) A f) : Controlled r A f :=
  (show Differentiable ℝ f ∧ Controlled r A f ∧ Controlled r A (deriv f) from h).2.1

theorem Controlled.value (h : Controlled r A f) (t : ℝ) : ‖f t‖ ≤ A := by
  induction r with
  | zero => rw [Controlled] at h; exact h.2 t
  | succ r ih => exact ih h.down

theorem Controlled.cont (h : Controlled r A f) : Continuous f := by
  cases r with
  | zero => rw [Controlled] at h; exact h.1
  | succ r => rw [Controlled] at h; exact h.1.continuous

theorem Controlled.mono (h : Controlled r A f) (he : A ≤ B) : Controlled r B f := by
  induction r generalizing f with
  | zero => rw [Controlled]; exact ⟨h.cont,fun t ↦ (h.value t).trans he⟩
  | succ r ih =>
    rw [Controlled] at h ⊢
    exact ⟨h.1,ih h.2.1,ih h.2.2⟩

theorem Controlled.sum (h : Controlled r A f) (g' : Controlled r B g) :
    Controlled r (A+B) (fun t ↦ f t+g t) := by
  induction r generalizing f g with
  | zero =>
    rw [Controlled]
    exact ⟨h.cont.add g'.cont,fun t ↦ (norm_add_le _ _).trans (add_le_add (h.value t) (g'.value t))⟩
  | succ r ih =>
    rw [Controlled] at h g' ⊢
    refine ⟨h.1.add g'.1,ih h.2.1 g'.2.1,?_⟩
    have he : deriv (fun t ↦ f t+g t) = fun t ↦ deriv f t + deriv g t := by
      funext t
      exact ((h.1 t).hasDerivAt.add (g'.1 t).hasDerivAt).deriv
    rw [he]
    exact ih h.2.2 g'.2.2

theorem Controlled.negate (h : Controlled r A f) :
    Controlled r A (fun t ↦ -f t) := by
  induction r generalizing f with
  | zero =>
    rw [Controlled]
    exact ⟨h.cont.neg,fun t ↦ by rw [norm_neg]; exact h.value _⟩
  | succ r ih =>
    rw [Controlled] at h ⊢
    refine ⟨h.1.neg,ih h.2.1,?_⟩
    have he : deriv (fun t ↦ -f t) = fun t ↦ -deriv f t := by
      funext t
      exact (h.1 t).hasDerivAt.neg.deriv
    rw [he]
    exact ih h.2.2

theorem controlled_const (r : ℕ) (c : E) {A : ℝ} (hc : ‖c‖ ≤ A) :
    Controlled r A (fun _ ↦ c) := by
  induction r generalizing c with
  | zero => rw [Controlled]; exact ⟨continuous_const,fun _ ↦ hc⟩
  | succ r ih =>
    rw [Controlled]
    refine ⟨differentiable_const c,ih c hc,?_⟩
    have he : deriv (fun _ : ℝ ↦ c) = fun _ ↦ (0:E) :=
      funext fun t ↦ (hasDerivAt_const t c).deriv
    rw [he]
    exact ih 0 (by rw [norm_zero]; exact (norm_nonneg _).trans hc)

#print axioms Controlled.down
#print axioms Controlled.value
#print axioms Controlled.cont
#print axioms Controlled.mono
#print axioms Controlled.sum
#print axioms Controlled.negate
#print axioms controlled_const
end Helmholtz.Paper.Stationary
end
