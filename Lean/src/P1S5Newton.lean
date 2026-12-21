import P1S5Control
import CoGeneratorMap

/-!
Class C. Lemma 5.9, source/main.tex 3030–3056, 3094–3102.
Uniform estimates for the true half iterate from finite forward differences.
No interpolation bound is assumed. The number of interpolation nodes can
vary with the jet coordinate.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Set Helmholtz.Concentration.MetricPair
open scoped Polynomial
set_option maxHeartbeats 1450000

variable {D : ℕ} {A : ℝ} {F : Family} {c : ℝ → ℝ}

def iterDiff (F : Family) (n : ℕ) : Family := fun a x i =>
  ((diffOp (F a))^[n+1]) (fun y => y i) x

def iterCost (c : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => c
  | n+1 => fun b => iterCost c n (b+c b) + iterCost c n b

theorem difference (hf : Moves D A F c) (n : ℕ) :
    Step D A (iterDiff F n) (iterCost c n) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    have he : iterDiff F (n+1) =
        fun a x i => iterDiff F n a (F a x) i - iterDiff F n a x i := by
      funext a x i
      unfold iterDiff
      rw [Function.iterate_succ_apply']
      rfl
    rw [he,iterCost]
    exact (ih.comp hf).sub ih

def orbitN (F : Family) (z : ℂ) (n : ℕ) : Family := fun a x i =>
  (interpolant (F a) (fun y => y i) x n).eval z

def orbitCost (c : ℝ → ℝ) (z : ℂ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | n+1 => fun b => orbitCost c z n b + ‖(newton (n+1)).eval z‖*iterCost c n b

theorem interpolated (hf : Moves D A F c) (z : ℂ) (n : ℕ) :
    Moves D A (orbitN F z n) (orbitCost c z n) := by
  induction n with
  | zero =>
    intro B _
    refine ⟨le_rfl,?_⟩
    intro h α τ a x hh ht ha hx n r hn
    simp [diff,orbitN,interpolant,orbitCost]
  | succ n ih =>
    have he : diff (orbitN F z (n+1)) =
        fun a x i => diff (orbitN F z n) a x i +
          (newton (n+1)).eval z * iterDiff F n a x i := by
      funext a x i
      simp only [diff,orbitN,interpolant,Polynomial.eval_add,Polynomial.eval_mul,
        Polynomial.eval_C,iterDiff]
      ring
    unfold Moves at ih ⊢
    rw [he,orbitCost]
    exact ih.add ((difference hf n).scale _)

def halfIter (F : Family) (z : ℂ) : Family :=
  fun a => orbit (F a) (fun i => order i + 1) z

def halfCost (D : ℕ) (c : ℝ → ℝ) (z : ℂ) (b : ℝ) :=
  cap D (fun n _ => orbitCost c z (n+1) b)

theorem half_eval (a : GeneratorData) (x : AngularJet) (z : ℂ) (n r : ℕ) :
    diff (halfIter F z) a x (n,r) = diff (orbitN F z (n+1)) a x (n,r) := by
  unfold diff halfIter orbit orbitN order
  rfl

theorem half (hf : Moves D A F c) (z : ℂ) :
    Moves D A (halfIter F z) (halfCost D c z) := by
  intro B hb
  refine ⟨cap_nonneg _ _,?_⟩
  intro h α τ a x hh ht ha hx n r hn
  have hp := hh.1
  rw [half_eval,halfCost]
  exact ((interpolated hf z (n+1) hb).2 hh ht ha hx n r hn).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_cap (by omega : n ≤ D) (by omega : r ≤ D)
        (fun n _ => orbitCost c z (n+1) B)) (by positivity)) ht.1)

theorem pair_control (D : ℕ) (hA : 0 ≤ A) :
    ∃ c : ℝ → ℝ, Moves D A (fun a => pairAction a) c := by
  have hp := (forward D hA).comp (forward D hA).bar
  exact ⟨_,(half hp (1/2)).comp (backward D hA).bar⟩

theorem inverse_control (D : ℕ) (hA : 0 ≤ A) :
    ∃ c : ℝ → ℝ, Moves D A (fun a => (pairAction a).symm) c := by
  have hp := (forward D hA).comp (forward D hA).bar
  exact ⟨_,(forward D hA).bar.comp (half hp (-(1/2)))⟩

#print axioms difference
#print axioms interpolated
#print axioms half_eval
#print axioms half
#print axioms pair_control
#print axioms inverse_control
end Helmholtz.P1S5Flow
end
