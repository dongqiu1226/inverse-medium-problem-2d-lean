import Helmholtz.P1S6OneSided

/-! Lemma 6.3, lines 2513–2555. Class C. Rough stability of a normalized difference under a pointwise perturbation, and commutation with arbitrary linear maps. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Difference

variable {t b C : ℝ} {m : ℕ} {f g : ℝ → F}

theorem perturb (h : ∀ s : ℝ, 0 ≤ s → s ≤ m → ‖f (b+s*t) - g (b+s*t)‖ ≤ C) :
    ‖step t m f b - step t m g b‖ ≤ (2*|t|⁻¹)^m*C := by
  induction m generalizing b with
  | zero => simpa [step] using h 0 le_rfl (by simp)
  | succ m ih =>
    have ha := ih (b:=b+t) (fun s h1 h2 => by
      rw [show b+t+s*t=b+(s+1)*t by ring]
      exact h (s+1) (by linarith) (by push_cast;linarith))
    have hb := ih (b:=b) (fun s h1 h2 => h s h1 (by push_cast;linarith))
    simp only [step]
    rw [← smul_sub,sub_sub_sub_comm,norm_smul,Real.norm_eq_abs,abs_inv]
    refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ha hb))
      (inv_nonneg.mpr (abs_nonneg _))).trans_eq ?_
    ring

theorem step_zero {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (t b : ℝ) (m : ℕ) :
    step t m (fun _ => (0:W)) b = 0 := by
  induction m generalizing b with
  | zero => rfl
  | succ m ih => simp [step,ih]

theorem linear (L : E →ₗ[ℝ] F) (t b : ℝ) (m : ℕ) (f : ℝ → E) :
    step t m (fun s => L (f s)) b = L (step t m f b) := by
  induction m generalizing b with
  | zero => rfl
  | succ m ih => simp only [step,ih,map_smul,map_sub]

theorem step_sum {ι : Type*} (s : Finset ι) (t b : ℝ) (m : ℕ) (f : ι → ℝ → F) :
    step t m (fun u => ∑ i ∈ s, f i u) b = ∑ i ∈ s, step t m (f i) b := by
  induction m generalizing b with
  | zero => rfl
  | succ m ih => simp only [step,ih,← Finset.sum_sub_distrib,Finset.smul_sum]


#print axioms perturb
#print axioms step_zero
#print axioms linear
#print axioms step_sum
end Difference
end Helmholtz.Instability.P1Flow

