import Helmholtz.P1S6Characteristic
import Helmholtz.P1S6EllipticProduct

/-! Lemma 6.3, lines 2513–2555. Class C. Recursive elliptic coefficients with order -2, without any support assumption in momentum. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

variable (e : Fin 2 → E)

def offShell (N : ℝ) (x : Phase E) := M.Q N (pos x) - M.initialSource N x

def quotient (s : ℝ → Phase E → ℝ) (N : ℝ) (x : Phase E) := M.inverseSymbol N x * s N x

def ellipticSource : ℕ → ℝ → Phase E → ℝ
  | 0 => M.offShell
  | n+1 => fun N x => -∑ j : Fin (n+1),
      M.cp e (n+1-j.val) N (M.quotient (ellipticSource j.val) N) x
termination_by n => n

def C (m : ℕ) := M.quotient (M.ellipticSource e m)

theorem offShell_bound : Moderate M.offShell := by
  have he : M.offShell = fun N x => M.Q N (pos x) + -M.initialSource N x := by
    funext N x
    exact sub_eq_add_neg _ _
  rw [he]
  exact M.moderate_q.add M.moderate_initial.neg

theorem elliptic_bound (m : ℕ) : Moderate (M.ellipticSource e m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      rw [ellipticSource]
      exact M.offShell_bound
    | succ n =>
      have hs (j : Fin (n+1)) :=
        M.cp_bound e (M.divide_order (ih j.val j.isLt)) (n+1-j.val)
      rw [ellipticSource]
      exact (Moderate.sum_all (fun (j : Fin (n+1)) N =>
        M.cp e (n+1-j.val) N (M.quotient (M.ellipticSource e j.val) N)) hs).neg

theorem C_bound (m : ℕ) : Weighted (fun x => (W x)⁻¹) (M.C e m) :=
  M.divide_order (M.elliptic_bound e m)

#print axioms offShell
#print axioms quotient
#print axioms ellipticSource
#print axioms C
#print axioms offShell_bound
#print axioms elliptic_bound
#print axioms C_bound
end Model
end Helmholtz.Instability.P1Flow

