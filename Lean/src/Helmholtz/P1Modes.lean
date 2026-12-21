import Helmholtz.P1Intertwine
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Interval

/-! Section 6, lines 2365–2378, C. Construction by mode and order.
The mode solver returns the modulated correction, including Z_a.
Its only algebraic requirement is that it maps the zero source to zero.
Estimates on its error are a separate analytic condition. -/
noncomputable section
open Finset
namespace Helmholtz.Instability.P1Off

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
abbrev Op (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] := X →ₗ[ℝ] X

variable (p q : Op X) (solve : ℤ → Op X → Op X)

/-- The second component records L_{k+1}; order zero is the identity
and its effective potential is zero. -/
def table : ℕ → ((ℤ → Op X) × Op X)
  | 0 => (fun a => if a=0 then LinearMap.id else 0, 0)
  | k+1 =>
    let f := fun a : ℤ =>
      p.comp ((table k).1 (a-1)) + q.comp ((table k).1 (a+1)) -
        ∑ i : Fin k, ((table (i.val+1)).1 a).comp ((table (k-i.val)).2)
    (fun a => if a=0 then 0 else solve a (f a), f 0)
termination_by n => n
decreasing_by all_goals omega

def mode (k : ℕ) := (table p q solve k).1

def effective (k : ℕ) := (table p q solve (k+1)).2

def rhs (k : ℕ) (a : ℤ) :=
  p.comp (mode p q solve k (a-1)) + q.comp (mode p q solve k (a+1)) -
    ∑ i ∈ range k, (mode p q solve (i+1) a).comp (effective p q solve (k-1-i))

theorem initial (a : ℤ) : mode p q solve 0 a = if a=0 then LinearMap.id else 0 := by
  rw [mode,table]

theorem row (k : ℕ) :
    table p q solve (k+1) =
      (fun a => if a=0 then 0 else solve a (rhs p q solve k a), rhs p q solve k 0) := by
  have h (a : ℤ) : (∑ i : Fin k, ((table p q solve (i.val+1)).1 a).comp
       (table p q solve (k-i.val)).2) =
      ∑ i ∈ range k, (mode p q solve (i+1) a).comp (effective p q solve (k-1-i)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    unfold mode effective
    rw [show k-1-i.val+1=k-i.val by omega]
  rw [table]
  simp only [h,rhs,mode]

theorem mode_update (k : ℕ) (a : ℤ) :
    mode p q solve (k+1) a = if a=0 then 0 else solve a (rhs p q solve k a) := by
  rw [mode,row]

theorem zero_mode (k : ℕ) : effective p q solve k = rhs p q solve k 0 := by
  rw [effective,row]

def valid (k : ℕ) (a : ℤ) := -(k:ℤ) ≤ a ∧ a ≤ k ∧ a%2=(k:ℤ)%2

/-- Keep the support of the actual coefficients, not only a list of
potential frequencies. Odd orders have zero effective term. -/
theorem support_rows (hs : ∀ a, solve a 0 = 0) (k : ℕ) :
    (∀ a, ¬ valid k a → mode p q solve k a = 0) ∧
    (k%2=1 → (table p q solve k).2 = 0) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      constructor
      · intro a ha
        rw [initial,if_neg]
        intro h
        apply ha
        simp [h,valid]
      · omega
    | succ k =>
      have h (a : ℤ) (ha : ¬ valid (k+1) a) : rhs p q solve k a = 0 := by
        unfold valid at ha
        have he : (∑ i ∈ range k, (mode p q solve (i+1) a).comp
            (effective p q solve (k-1-i))) = 0 := by
          refine sum_eq_zero fun i hi => ?_
          have hi' := mem_range.mp hi
          by_cases hv : valid (i+1) a
          · unfold valid at hv
            unfold effective
            rw [(ih (k-1-i+1) (by omega)).2 (by omega),LinearMap.comp_zero]
          rw [(ih (i+1) (by omega)).1 a hv,LinearMap.zero_comp]
        rw [rhs,(ih k (by omega)).1 _ (by unfold valid; omega),
          (ih k (by omega)).1 _ (by unfold valid; omega),he]
        simp
      constructor
      · intro a ha
        rw [mode_update,h a ha,hs]
        simp
      · intro hk
        exact (zero_mode p q solve k).trans (h 0 (by unfold valid; omega))

theorem effective_even (hs : ∀ a, solve a 0 = 0) (i : ℕ) (hi : i%2=0) (x : X) :
    effective p q solve i x = 0 := by
  rw [effective,(support_rows p q solve hs (i+1)).2 (by omega)]
  rfl

#print axioms initial
#print axioms row
#print axioms mode_update
#print axioms zero_mode
#print axioms support_rows
#print axioms effective_even
end Helmholtz.Instability.P1Off
