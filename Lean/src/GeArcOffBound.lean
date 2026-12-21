import GeArcOff

/-!
Lemma 5.6, lines 1773–1774. Classification C.
Two successive amplitude shifts use second derivatives only for A.
The constants allow distinct bounds for the amplitude and phase.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

variable {a b M N κ : ℝ} {φ v u w z : Scalar} {f g h : ZAmp}

theorem modulated_bound (hab : a ≤ b) (κ : ℝ)
    (hf : ContinuousOn f (Icc a b)) (hc : ∀ x ∈ Icc a b, ‖f x‖ ≤ M)
    (hp : First φ v a b) : ‖modulated κ a b φ f‖ ≤ (b-a)*M := by
  have hi := modulated_mem hab κ hp hf
  calc
    _ ≤ ∫ x in a..b, ‖modulation κ φ x * f x‖ := by
      unfold modulated
      simp only [intervalIntegral.integral_of_le hab]
      exact norm_integral_le_integral_norm _
    _ ≤ ∫ _ in a..b, M := by
      refine intervalIntegral.integral_mono_on hab hi.norm intervalIntegrable_const ?_
      intro x hx
      rw [norm_mul,modulation_norm,one_mul]
      exact hc x hx
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]

def shiftD (f g h : ZAmp) (u w z : Scalar) (x : ℝ) :=
  shift g h u w x + shift f g w z x

theorem shifted (hf : FirstZ f g a b) (hg : FirstZ g h a b) (hu : Twice u w z a b) :
    FirstZ (shift f g u w) (shiftD f g h u w z) a b := by
  refine ⟨?_,(shift_cont hg hu.1).add (shift_cont hf hu.2)⟩
  intro t ht
  have h₁ := (hg.1 t ht).mul
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hu.1.1 t ht))
  have h₂ := (hf.1 t ht).mul
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hu.2.1 t ht))
  exact h₁.add h₂

theorem shift_norm {t : ℝ} (hf : ‖f t‖ ≤ M) (hg : ‖g t‖ ≤ M)
    (hu : |u t| ≤ N) (hw : |w t| ≤ N) :
    ‖shift f g u w t‖ ≤ 2*M*N := by
  have hm := (norm_nonneg _).trans hf
  unfold shift
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (add_le_add (mul_le_mul hg hu (abs_nonneg _) hm)
    (mul_le_mul hf hw (abs_nonneg _) hm)).trans_eq (by ring)

theorem first_decay (hab : a ≤ b) (κ : ℝ) (hp : First φ v a b)
    (hf : FirstZ f g a b) (hu : First u w a b)
    (hi : ∀ t ∈ Icc a b, v t*u t = 1)
    (he : f a = 0 ∧ f b = 0)
    (hc : ∀ t ∈ Icc a b, ‖f t‖ ≤ M ∧ ‖g t‖ ≤ M)
    (hd : ∀ t ∈ Icc a b, |u t| ≤ N ∧ |w t| ≤ N) :
    |κ| * ‖modulated κ a b φ f‖ ≤ (b-a)*(2*M*N) := by
  rw [← norm_rate,← norm_mul,off_parts hab κ hp hf hu hi he,norm_neg]
  exact modulated_bound hab κ (shift_cont hf hu)
    (fun t ht ↦ shift_norm (hc t ht).1 (hc t ht).2 (hd t ht).1 (hd t ht).2) hp

#print axioms modulated_bound
#print axioms shifted
#print axioms shift_norm
#print axioms first_decay
end Helmholtz.Simple.FiniteMorse.RealArc
end
