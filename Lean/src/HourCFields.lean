import HourCOrders

/-!
The propagation step uses a single unmodulated patch operator and a
single application of the outgoing resolvent. The effective potential,
the series and the right hand side of the gauge are constructed here.
-/
noncomputable section
open Finset
namespace Helmholtz.Instability.RealWindow
open P1Off

variable {J : ℕ} {Y : Type} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

structure Channel (J : ℕ) (Y : Type) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  P : Operators J Y X
  G : Point J Y → X →L[ℝ] X
  C : Point J Y → X →L[ℝ] ℂ
  u : Point J Y → X

structure Flow (D : Algebra J Y X) (E : Channel J Y X) where
  cost : ℕ
  ge : J ≤ cost
  field : ℕ → (Point J Y → X) → Prop
  initial : field cost E.u
  weak : ∀ l m v, l ≤ m → field l v → field m v
  zero : ∀ l, field l (fun _ => 0)
  add : ∀ l u v, field l u → field l v → field l (fun w => u w + v w)
  propagate : ∀ l m A v, D.localOp l A → field m v →
    field (l+m+cost) (fun w => E.G w (A w (v w)))
  inverse : ∀ w x, E.P w (E.G w x) = x

variable (D : Algebra J Y X) (E : Channel J Y X) (L : Flow D E) (solve : Solver J Y X)

def fieldAt (k : ℕ) (w : Point J Y) :=
  series (E.G w) (fun j => potential D solve j w) (E.u w) k

theorem fields_sum {ι : Type*} {f : ι → Point J Y → X} (b : Finset ι) (m : ℕ)
    (h : ∀ i ∈ b, L.field m (f i)) : L.field m (fun w => ∑ i ∈ b, f i w) := by
  classical
  induction b using Finset.induction_on with
  | empty => simpa only [sum_empty] using L.zero m
  | @insert i b hi ih =>
    simp only [sum_insert hi]
    exact L.add _ _ _ (h i (mem_insert_self _ _)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem field_order (hs : BoundedSolver D solve) (k : ℕ) :
    L.field ((k+1)*L.cost) (fieldAt D E solve k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      unfold fieldAt
      simpa only [series_zero,zero_add,one_mul] using L.initial
    | succ k =>
      have he : fieldAt D E solve (k+1) = (fun w =>
          ∑ i ∈ range (k+1), E.G w (potential D solve i w (fieldAt D E solve (k-i) w))) := by
        funext w
        simp only [fieldAt,series_step,source,map_sum]
      rw [he]
      refine fields_sum D E L (f := fun i w =>
        E.G w (potential D solve i w (fieldAt D E solve (k-i) w))) _ _ ?_
      intro i hi
      have hi' := mem_range.mp hi
      refine L.weak _ _ _ ?_ (L.propagate _ _ _ _
        (table_orders D solve hs i).2.1 (ih (k-i) (by omega)))
      calc
        i*J + (k-i+1)*L.cost + L.cost ≤
            i*L.cost + (k-i+1)*L.cost + L.cost :=
          add_le_add (add_le_add (Nat.mul_le_mul_left i L.ge) le_rfl) le_rfl
        _ = (k+1+1)*L.cost := by
          rw [← Nat.add_mul,show i+(k-i+1)=k+1 by omega,Nat.succ_mul (k+1)]

theorem field_split (hs : BoundedSolver D solve) (hz : ∀ w a, solve w a 0 = 0)
    (k : ℕ) (hodd : k%2=1) :
    L.field ((k+1)*L.cost) (fieldAt D E solve k) ∧ ∀ w, fieldAt D E solve k w = 0 := by
  refine ⟨field_order D E L solve hs k,?_⟩
  intro w
  exact series_even (E.G w) (fun j => potential D solve j w) (E.u w)
    (effective_even (shifted D 1 D.amp w) (shifted D (-1) D.amp w) (solve w) (hz w)) k hodd

/-- Localized functions supported in the patch domain of integration
are outgoing after applying P and are invisible to the homogeneous
test after applying P. -/
def CompactOutput (A : Operators J Y X) :=
  Large fun w => ∀ x, E.G w (E.P w (A w x)) = A w x ∧ E.C w (E.P w (A w x)) = 0

def defectAt (a : ℤ) (A : Operators J Y X) (v : Point J Y → X) (w : Point J Y) :=
  E.P w (solve w a (A w) (v w)) - solve w a (A w) (E.P w (v w)) - A w (v w)

def ModeEstimates (s : ℕ) : Prop :=
  ∀ a : ℤ, a ≠ 0 → ∀ l A, HasMode D a l A →
    CompactOutput E (fun w => solve w a (A w)) ∧
    Rapid (fun w => solve w a (A w) (E.P w (E.u w))) ∧
    ∀ m v, L.field m v → Estimate (l+m+L.cost) s (defectAt E solve a A v)

theorem budget {i j n : ℕ} (hi : i ≤ j) (hj : j ≤ n) :
    i*J + (j-i+1)*L.cost + L.cost ≤ (n+2)*L.cost := by
  calc
    _ ≤ i*L.cost + (j-i+1)*L.cost + L.cost :=
      add_le_add (add_le_add (Nat.mul_le_mul_left i L.ge) le_rfl) le_rfl
    _ = (j+2)*L.cost := by
      rw [← Nat.add_mul,show i+(j-i+1)=j+1 by omega,Nat.succ_mul (j+1)]
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem truncation {s : ℕ} (hs : BoundedSolver D solve) (h : ModeEstimates D E L solve s)
    (b : ℝ) (n : ℕ) (hsn : b + (((n+2)*L.cost : ℕ):ℝ) + 1 ≤ (s:ℝ))
    (i j : ℕ) (hi : i ≤ j) (hj : j ≤ n) (a : ℤ) (ha : a ≠ 0) :
    Large fun w =>
      let B := solve w a (input D solve i a w)
      (∀ x, E.G w (E.P w (B x)) = B x ∧ E.C w (E.P w (B x)) = 0) ∧
      ‖B (E.P w (E.u w))‖ ≤ w.N^(-b) ∧
      ‖defectAt E solve a (input D solve i a) (fieldAt D E solve (j-i)) w‖ ≤ w.N^(-b) := by
  obtain ⟨ho,hc,he⟩ := h a ha _ _ ((table_orders D solve hs i).1 a)
  have hd := he _ _ (field_order D E L solve hs (j-i))
  have hh := ((hc s).weaken (Nat.zero_le ((n+2)*L.cost))).absorb hsn
  exact Large.and ho (hh.and ((hd.weaken (budget D E L hi hj)).absorb hsn))

#print axioms field_order
#print axioms field_split
#print axioms truncation
end Helmholtz.Instability.RealWindow
end
