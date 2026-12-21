import Helmholtz.P1S6AxisOscillator
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Lemma 6.2, lines 2221–2237, 2391–2401. Class C. The strip metric reduces to an exact oscillator, with no linearization or small-angle approximation. -/
noncomputable section
open Set Real
namespace Helmholtz.Instability.P1Flow.Axis

variable {Y Z y v : ℝ → ℝ} {l p s : ℝ}


set_option maxHeartbeats 500000 in
theorem strip_parity (hs : 0 < s) (hp : p ≠ 0) (hl : 0 < l)
    (hy : ∀ r ∈ Icc 0 s, HasDerivAt y (2*v r) r)
    (hv : ∀ r ∈ Icc 0 s, HasDerivAt v
      (-(2*l*sinh (l*y r))/cosh (l*y r)^3) r)
    (hk : ∀ r ∈ Icc 0 s, p^2 + v r^2 = 1/cosh (l*y r)^2)
    (hc : cos (2*l*p*s) = -1) (hn : sin (2*l*p*s) = 0) :
    y s = -y 0 ∧ v s = -v 0 := by
  let Y := fun r => sinh (l*y r)
  let Z := fun r => cosh (l*y r)*v r
  have hY (r : ℝ) (hr : r ∈ Icc 0 s) : HasDerivAt Y (2*l*Z r) r := by
    convert ((hy r hr).const_mul l).sinh using 1
    unfold Z
    ring
  have hZ (r : ℝ) (hr : r ∈ Icc 0 s) : HasDerivAt Z (-(2*l*p^2)*Y r) r := by
    have hdv := (((hy r hr).const_mul l).cosh.mul (hv r hr))
    have he : -(2*l*p^2)*Y r = sinh (l*y r)*(l*(2*v r))*v r +
        cosh (l*y r)*(-(2*l*sinh (l*y r))/cosh (l*y r)^3) := by
      unfold Y
      have hd := (cosh_pos (l*y r)).ne'
      trans 2*l*sinh (l*y r) * (v r^2 - 1/cosh (l*y r)^2)
      · rw [← hk r hr]
        ring
      field_simp
      ring
    rw [he]
    exact hdv
  obtain ⟨h₁,h₂⟩ := half_oscillator hs hp hY hZ hc hn
  have he : y s = -y 0 := by
    apply mul_left_cancel₀ hl.ne'
    apply sinh_injective
    rw [mul_neg,sinh_neg]
    exact h₁
  refine ⟨he,?_⟩
  unfold Z at h₂
  rw [he,mul_neg,cosh_neg,← mul_neg] at h₂
  exact mul_left_cancel₀ (cosh_pos _).ne' h₂

theorem phase_angle {σ : ℝ} (hσ : |σ| = 1) (he : 2*l*p*s = σ*π) :
    cos (2*l*p*s) = -1 ∧ sin (2*l*p*s) = 0 := by
  rw [he]
  rcases le_total 0 σ with h|h
  · rw [abs_of_nonneg h] at hσ
    rw [hσ,one_mul]
    exact ⟨cos_pi,sin_pi⟩
  rw [abs_of_nonpos h] at hσ
  rw [show σ = -1 by linarith,neg_one_mul,cos_neg,sin_neg,sin_pi,neg_zero]
  exact ⟨cos_pi,rfl⟩

#print axioms strip_parity
#print axioms phase_angle
end Helmholtz.Instability.P1Flow.Axis

