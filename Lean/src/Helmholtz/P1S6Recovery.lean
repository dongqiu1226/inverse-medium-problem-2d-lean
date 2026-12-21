import Helmholtz.P1S6DifferenceRules
import Helmholtz.P1S6Quotient
import Helmholtz.P1S6StepLoss

/-! Lemma 6.3, lines 2513–2555. Class C. Recover the true derivative from a zeroth order approximation. No derivatives of the error or of the quantization are hypotheses. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Difference

variable {x : Regime} {m L : ℕ} {B C : ℝ}

theorem recovery (hh : x.h ≤ 1) (hB : 0 ≤ B)
    (f : ℝ → F) (g : ℝ → E) (J : E →ₗ[ℝ] F)
    (hd : ∀ i < m+1, ∀ u, |u| ≤ (x.N^3)⁻¹ → DifferentiableAt ℝ (iteratedDeriv i f) u)
    (he : ∀ u, |u| ≤ (x.N^3)⁻¹ → ‖iteratedDeriv (m+1) f u‖ ≤ B*x.h⁻¹^(m+5))
    (ha : ∀ u, |u| ≤ (x.N^3)⁻¹ → ‖f u - J (g u)‖ ≤ C*x.h^(loss m)*x.N^L) :
    ‖iteratedDeriv m f x.b‖ ≤ ‖J (step (increment m x) m g x.b)‖ +
      C*cost m*x.N^(3*m+L) + B*x.h⁻¹ := by
  have hp := x.hp
  have hs : ‖step (increment m x) m f x.b - iteratedDeriv m f x.b‖ ≤ B*x.h⁻¹ := by
    have h := accuracy (f:=fun j => iteratedDeriv j f) (b:=x.b)
      (C:=B*x.h⁻¹^(m+5)) (increment_ne m x) (by positivity)
      (fun i hi s hlo hhi => by
        rw [iteratedDeriv_succ]
        exact (hd i hi _ (contained m x s hlo hhi)).hasDerivAt)
      (fun s hlo hhi => he _ (contained m x s hlo hhi))
    rw [iteratedDeriv_zero] at h
    exact h.trans (by simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left (coarse_loss m x hh) hB)
  have hw := perturb (m:=m) (t:=increment m x) (b:=x.b) (f:=f) (g:=fun u => J (g u))
    (fun s hlo hhi => ha _ (contained m x s hlo hhi))
  rw [linear,noisy_cost m L x hh] at hw
  have aux {u v : F} {a b : ℝ} (hu : ‖u‖ ≤ a) (hv : ‖u-v‖ ≤ b) : ‖v‖ ≤ a+b := by
    have h := (norm_sub_le u (u-v)).trans (add_le_add hu hv)
    rwa [sub_sub_cancel] at h
  rw [norm_sub_rev] at hw
  exact aux (aux le_rfl hw) hs


#print axioms recovery
end Difference
end Helmholtz.Instability.P1Flow

