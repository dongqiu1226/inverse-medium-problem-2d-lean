import Helmholtz.P1S6Differential
import Helmholtz.P1S6Characteristic
import Helmholtz.P1S6ModelPrimitive

/-! Lemma 6.3, lines 2513–2555. Class C. Construct the full coefficient sequence and prove all polynomial derivative estimates by strong induction. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

variable (e : Fin 2 → E)

def amplitude (s : ℝ → Phase E → ℝ) (N : ℝ) (x : Phase E) := -M.carry lee s N x

def source : ℕ → ℝ → Phase E → ℝ
  | 0 => M.initialSource
  | n+1 => fun N x => -∑ j : Fin (n+1),
      M.D e (n+1-j.val) N (M.amplitude lee (source j.val) N) x
termination_by n => n

def coefficient (m : ℕ) := M.amplitude lee (M.source lee e m)

theorem source_bound (m : ℕ) : Moderate (M.source lee e m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      rw [source]
      exact M.moderate_initial
    | succ n =>
      have hs (j : Fin (n+1)) :=
        M.D_bound e (M.moderate_primitive lee (ih j.val j.isLt)) (n+1-j.val)
      rw [source]
      exact (Moderate.sum_all (fun (j : Fin (n+1)) N =>
        M.D e (n+1-j.val) N (M.amplitude lee (M.source lee e j.val) N)) hs).neg

theorem coefficient_bound (m : ℕ) : Moderate (M.coefficient lee e m) :=
  M.moderate_primitive lee (M.source_bound lee e m)

#print axioms amplitude
#print axioms source
#print axioms coefficient
#print axioms source_bound
#print axioms coefficient_bound
end Model
end Helmholtz.Instability.P1Flow

