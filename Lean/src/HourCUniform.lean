import HourCSolver

/-!
One finite threshold works for the entire table, including all lower
Born orders. This permits taking N large before k and the two angles.
-/
noncomputable section
open Finset
namespace Helmholtz.Instability.RealWindow
open P1Off

variable {J : ℕ} {Y : Type} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {D : Algebra J Y X} {E : Channel J Y X} {L : Flow D E}
  {S I : Type*} [AddCommGroup S] [Module ℝ S]
  {p : OffAxis.Jets S I} {c R : ℝ}

def OneEntry (D : Algebra J Y X) (E : Channel J Y X) (sol : Solver J Y X)
    (b : ℝ) (j i : ℕ) (a : ℤ) (w : Point J Y) : Prop :=
  a ≠ 0 →
    let B := sol w a (input D sol i a w)
    (∀ x, E.G w (E.P w (B x)) = B x ∧ E.C w (E.P w (B x)) = 0) ∧
    ‖B (E.P w (E.u w))‖ ≤ w.N^(-b) ∧
    ‖defectAt E sol a (input D sol i a) (fieldAt D E sol (j-i)) w‖ ≤ w.N^(-b)

def TableAt (D : Algebra J Y X) (E : Channel J Y X) (sol : Solver J Y X)
    (b : ℝ) (n : ℕ) (w : Point J Y) :=
  ∀ j ∈ range (n+1), ∀ i ∈ range (j+1), ∀ a ∈ band (i+1), OneEntry D E sol b j i a w

theorem large_table {sol : Solver J Y X} {s : ℕ} (hs : BoundedSolver D sol)
    (he : ModeEstimates D E L sol s) (n : ℕ) (b : ℝ)
    (hn : b + (((n+2)*L.cost : ℕ):ℝ) + 1 ≤ (s:ℝ)) :
    Large (TableAt D E sol b n) := by
  unfold TableAt
  refine large_all (range (n+1)) (P := fun j w =>
    ∀ i ∈ range (j+1), ∀ a ∈ band (i+1), OneEntry D E sol b j i a w) ?_
  intro j hj
  refine large_all (range (j+1))
    (P := fun i w => ∀ a ∈ band (i+1), OneEntry D E sol b j i a w) ?_
  intro i hi
  refine large_all (band (i+1)) (P := OneEntry D E sol b j i) ?_
  intro a _
  by_cases ha : a = 0
  · exact ⟨0,fun w _ h => (h ha).elim⟩
  exact (truncation D E L sol hs he b n hn i j
    (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj)) a ha).mono
      (fun _ h _ => h)

def Concrete (G : X →L[ℝ] X) (C : X →L[ℝ] ℂ) (p q : Op X) (u : X) (n : ℕ) (ε : ℝ) : Prop :=
  ∃ (P : Op X) (solve : ℤ → Op X → Op X),
    let V := effective p q solve
    (∀ a, solve a 0 = 0) ∧
    (∀ j ≤ n, P (G (source G V u j)) = source G V u j) ∧
    (∀ j ≤ n, ∀ a ∈ band (j+1), a ≠ 0 → ‖solve a (rhs p q solve j a) (P u)‖ ≤ ε) ∧
    (∀ j ≤ n, ∀ a ∈ band (j+1), a ≠ 0 → ∀ v,
      G (P (solve a (rhs p q solve j a) v)) = solve a (rhs p q solve j a) v) ∧
    (∀ j ≤ n, ∀ a ∈ band (j+1), a ≠ 0 → ∀ v, C (P (solve a (rhs p q solve j a) v)) = 0) ∧
    ∀ j ≤ n, ∀ i ≤ j, ∀ a ∈ band (i+1), a ≠ 0 →
      ‖modal_error P p q solve i a (series G V u (j-i))‖ ≤ ε

theorem concrete_of_table (L : Flow D E) {sol : Solver J Y X} {b : ℝ} {n : ℕ} {w : Point J Y}
    (hz : ∀ a, sol w a 0 = 0) (h : TableAt D E sol b n w) (k : ℕ) (hk : k ≤ n) :
    Concrete (E.G w) (E.C w) (shifted D 1 D.amp w) (shifted D (-1) D.amp w)
      (E.u w) k (w.N^(-b)) := by
  have entry (j : ℕ) (hj : j ≤ k) (i : ℕ) (hi : i ≤ j) :=
    h j (mem_range.mpr (by omega)) i (mem_range.mpr (by omega))
  refine ⟨E.P w,sol w,hz,fun _ _ => L.inverse w _,?_,?_,?_,?_⟩
  · intro j hj a ha hn
    exact (entry j hj j le_rfl a ha hn).2.1
  · intro j hj a ha hn v
    exact ((entry j hj j le_rfl a ha hn).1 v).1
  · intro j hj a ha hn v
    exact ((entry j hj j le_rfl a ha hn).1 v).2
  · intro j hj i hi a ha hn
    rw [modal_error,if_neg hn]
    exact (entry j hj i hi a ha hn).2.2

theorem uniform_concrete {hp : OffAxis.Chart p c R} (K : Calculus L hp) (n : ℕ) (b : ℝ) :
    Large fun w : Point J Y => ∀ k ≤ n,
      Concrete (E.G w) (E.C w) (shifted D 1 D.amp w) (shifted D (-1) D.amp w)
        (E.u w) k (w.N^(-b)) := by
  obtain ⟨s,hs⟩ := exists_nat_gt (b + (((n+2)*L.cost : ℕ):ℝ) + 1)
  have ht := large_table (solver_order K s) (solver_estimates K s) n b hs.le
  exact ht.mono (fun w hw => concrete_of_table L (solver_zero K s w) hw)

#print axioms large_table
#print axioms concrete_of_table
#print axioms uniform_concrete
end Helmholtz.Instability.RealWindow
end
