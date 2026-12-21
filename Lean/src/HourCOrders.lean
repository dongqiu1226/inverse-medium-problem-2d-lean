import HourCIteration
import Helmholtz.P1ModeBound

/-!
Order budgets for the actual recursive table in Helmholtz.P1Modes.
The representation Z_a A is retained through the recursion. In
particular no composition rule for a pseudodifferential operator on
the left of an oscillatory harmonic is used.
-/
noncomputable section
open Finset
namespace Helmholtz.Instability.RealWindow
open P1Off

variable {J : ℕ} {Y : Type} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

abbrev Operators (J : ℕ) (Y : Type) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  Point J Y → Op X
abbrev Solver (J : ℕ) (Y : Type) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  Point J Y → ℤ → Op X → Op X

structure Algebra (J : ℕ) (Y : Type) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  Z : ℤ → Operators J Y X
  amp : Operators J Y X
  unit : ∀ w, Z 0 w = LinearMap.id
  group : ∀ a b w, (Z a w).comp (Z b w) = Z (a+b) w
  commute : ∀ a w, (amp w).comp (Z a w) = (Z a w).comp (amp w)
  localOp : ℕ → Operators J Y X → Prop
  base : localOp 0 amp
  zero : ∀ l, localOp l (fun _ => 0)
  add : ∀ l A B, localOp l A → localOp l B → localOp l (fun w => A w + B w)
  sub : ∀ l A B, localOp l A → localOp l B → localOp l (fun w => A w - B w)
  mul : ∀ l m A B, localOp l A → localOp m B → localOp (l+m) (fun w => (A w).comp (B w))

variable (D : Algebra J Y X)

def shifted (a : ℤ) (A : Operators J Y X) : Operators J Y X :=
  fun w => (D.Z a w).comp (A w)

def HasMode (a : ℤ) (l : ℕ) (A : Operators J Y X) :=
  D.localOp l (shifted D (-a) A)

theorem shifted_shifted (a b : ℤ) (A : Operators J Y X) :
    shifted D a (shifted D b A) = shifted D (a+b) A := by
  funext w
  change (D.Z a w).comp ((D.Z b w).comp (A w)) = _
  rw [← LinearMap.comp_assoc,D.group]
  rfl

theorem shifted_zero (A : Operators J Y X) : shifted D 0 A = A := by
  funext w
  simp only [shifted,D.unit,LinearMap.id_comp]

theorem has_shift {l : ℕ} {A : Operators J Y X} (h : D.localOp l A) (a : ℤ) :
    HasMode D a l (shifted D a A) := by
  rw [HasMode,shifted_shifted,neg_add_cancel,shifted_zero]
  exact h

theorem mode_at_zero {l : ℕ} {A : Operators J Y X} :
    HasMode D 0 l A ↔ D.localOp l A := by rw [HasMode,neg_zero,shifted_zero]

theorem has_zero (a : ℤ) (l : ℕ) : HasMode D a l (fun _ => 0) := by
  unfold HasMode shifted
  simp only [LinearMap.comp_zero]
  exact D.zero l

variable {D} {l m : ℕ} {a : ℤ} {A B : Operators J Y X}

theorem HasMode.add (hA : HasMode D a l A) (hB : HasMode D a l B) :
    HasMode D a l (fun w => A w + B w) := by
  have h := D.add l _ _ hA hB
  unfold HasMode shifted
  simpa only [shifted,LinearMap.comp_add] using h

theorem HasMode.sub (hA : HasMode D a l A) (hB : HasMode D a l B) :
    HasMode D a l (fun w => A w - B w) := by
  have h := D.sub l _ _ hA hB
  unfold HasMode shifted
  simpa only [shifted,LinearMap.comp_sub] using h

theorem HasMode.right (hA : HasMode D a l A) (hB : D.localOp m B) :
    HasMode D a (l+m) (fun w => (A w).comp (B w)) := by
  have h := D.mul l m _ _ hA hB
  unfold HasMode shifted
  simpa only [shifted,LinearMap.comp_assoc] using h

theorem HasMode.left (hA : HasMode D a l A) (b : ℤ) :
    HasMode D (b+a) l (fun w => (shifted D b D.amp w).comp (A w)) := by
  have h := D.mul 0 l _ _ D.base hA
  rw [zero_add] at h
  have he : shifted D (-(b+a)) (fun w => (shifted D b D.amp w).comp (A w)) =
      (fun w => (D.amp w).comp (shifted D (-a) A w)) := by
    funext w
    unfold shifted
    rw [← LinearMap.comp_assoc,← LinearMap.comp_assoc,D.group,
      show -(b+a)+b = -a by omega,← D.commute,LinearMap.comp_assoc]
  rw [HasMode,he]
  exact h

theorem sum_modes {ι : Type*} {F : ι → Operators J Y X} (b : Finset ι)
    (h : ∀ i ∈ b, HasMode D a l (F i)) : HasMode D a l (fun w => ∑ i ∈ b, F i w) := by
  classical
  induction b using Finset.induction_on with
  | empty => simpa only [sum_empty] using has_zero D a l
  | @insert i b hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

variable (D) (solve : Solver J Y X)

def coeff (k : ℕ) (a : ℤ) : Operators J Y X :=
  fun w => mode (shifted D 1 D.amp w) (shifted D (-1) D.amp w) (solve w) k a

def input (k : ℕ) (a : ℤ) : Operators J Y X :=
  fun w => rhs (shifted D 1 D.amp w) (shifted D (-1) D.amp w) (solve w) k a

def potential (k : ℕ) : Operators J Y X :=
  fun w => effective (shifted D 1 D.amp w) (shifted D (-1) D.amp w) (solve w) k

def BoundedSolver : Prop :=
  ∀ a : ℤ, a ≠ 0 → ∀ l A, HasMode D a l A →
    HasMode D a (l+J) (fun w => solve w a (A w))

theorem shifted_initial (b a : ℤ) : HasMode D (b+a) 0
    (fun w => (shifted D b D.amp w).comp (coeff D solve 0 a w)) := by
  by_cases ha : a = 0
  · subst a
    simpa [coeff,initial] using has_shift D D.base b
  simp only [coeff,initial,if_neg ha,LinearMap.comp_zero]
  exact has_zero D _ _

theorem table_orders (hs : BoundedSolver D solve) (k : ℕ) :
    (∀ a : ℤ, HasMode D a (k*J) (input D solve k a)) ∧
    D.localOp (k*J) (potential D solve k) ∧
    ∀ a : ℤ, HasMode D a ((k+1)*J) (coeff D solve (k+1) a) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have shift_bound (b a : ℤ) : HasMode D (b+a) (k*J)
        (fun w => (shifted D b D.amp w).comp (coeff D solve k a w)) := by
      cases k with
      | zero => rw [zero_mul]; exact shifted_initial D solve b a
      | succ k => exact ((ih k (by omega)).2.2 a).left b
    have hi (a : ℤ) : HasMode D a (k*J) (input D solve k a) := by
      have h₁ := shift_bound 1 (a-1)
      have h₂ := shift_bound (-1) (a+1)
      rw [show (1:ℤ)+(a-1)=a by omega] at h₁
      rw [show (-1:ℤ)+(a+1)=a by omega] at h₂
      change HasMode D a (k*J) (fun w =>
        (shifted D 1 D.amp w).comp (coeff D solve k (a-1) w) +
        (shifted D (-1) D.amp w).comp (coeff D solve k (a+1) w) -
        ∑ i ∈ range k, (coeff D solve (i+1) a w).comp (potential D solve (k-1-i) w))
      refine (h₁.add h₂).sub (sum_modes (F := fun i w =>
        (coeff D solve (i+1) a w).comp (potential D solve (k-1-i) w)) _ ?_)
      intro i hm
      have hlt := mem_range.mp hm
      have h := ((ih i hlt).2.2 a).right (ih (k-1-i) (by omega)).2.1
      rw [← Nat.add_mul,show i+1+(k-1-i)=k by omega] at h
      exact h
    refine ⟨hi,?_,?_⟩
    · have he : potential D solve k = input D solve k 0 := by
        funext w
        exact zero_mode _ _ _ _
      rw [he]
      exact (mode_at_zero D).mp (hi 0)
    intro a
    by_cases ha : a = 0
    · unfold coeff
      simp only [mode_update,if_pos ha]
      exact has_zero D _ _
    rw [Nat.succ_mul]
    unfold coeff
    simp only [mode_update,if_neg ha]
    exact hs a ha _ _ (hi a)

#print axioms HasMode.left
#print axioms table_orders
end Helmholtz.Instability.RealWindow
end
