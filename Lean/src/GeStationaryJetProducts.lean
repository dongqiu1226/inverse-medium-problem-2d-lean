import GeStationaryJets

/-!
Lemma 5.7, lines 1878–1885. Classification C.
Leibniz product estimates on one arclength variable, and real to
complex scalar extension with no loss.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real ComplexConjugate

variable {K : Type} [NormedField K] [NormedAlgebra ℝ K]
  {f g : ℝ → K} {r : ℕ} {A B : ℝ}

theorem Controlled.multiply (hf : Controlled r A f) (hg : Controlled r B g) :
    Controlled r ((2:ℝ)^r*A*B) (fun t ↦ f t*g t) := by
  have ha := (norm_nonneg _).trans (hf.value 0)
  have hb := (norm_nonneg _).trans (hg.value 0)
  induction r generalizing f g with
  | zero =>
    rw [Controlled,pow_zero,one_mul]
    refine ⟨hf.cont.mul hg.cont,?_⟩
    intro t
    rw [norm_mul]
    exact mul_le_mul (hf.value t) (hg.value t) (norm_nonneg _) ha
  | succ r ih =>
    rw [Controlled] at hf hg ⊢
    have h₀ : 2^(r+1)*A*B = 2^r*A*B + 2^r*A*B := by ring
    rw [h₀]
    refine ⟨hf.1.mul hg.1,
      (ih hf.2.1 hg.2.1).mono (le_add_of_nonneg_right (by positivity)),?_⟩
    have he : deriv (fun t ↦ f t*g t) =
        fun t ↦ deriv f t*g t + f t*deriv g t := by
      funext t
      exact ((hf.1 t).hasDerivAt.mul (hg.1 t).hasDerivAt).deriv
    rw [he]
    exact (ih hf.2.2 hg.2.1).sum (ih hf.2.1 hg.2.2)

theorem Controlled.complexify {a : ℝ → ℝ} (hf : Controlled r A a) :
    Controlled r A (fun t ↦ (a t : ℂ)) := by
  induction r generalizing a with
  | zero =>
    rw [Controlled]
    refine ⟨Complex.continuous_ofReal.comp hf.cont,?_⟩
    intro t
    rw [Complex.norm_real]
    exact hf.value t
  | succ r ih =>
    rw [Controlled] at hf ⊢
    have hd (t : ℝ) : HasDerivAt (fun s ↦ (a s:ℂ)) ((deriv a t:ℝ):ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hf.1 t).hasDerivAt
    have he : deriv (fun s ↦ (a s:ℂ)) = fun s ↦ ((deriv a s:ℝ):ℂ) :=
      funext fun t ↦ (hd t).deriv
    rw [he]
    exact ⟨fun t ↦ (hd t).differentiableAt,ih hf.2.1,ih hf.2.2⟩

#print axioms Controlled.multiply
#print axioms Controlled.complexify
end Helmholtz.Paper.Stationary
end
