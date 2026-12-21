import InxHarmonics

/-!
TeX 2365–2375. Construct every coefficient through a specified finite
degree. At the last step B₀ Lⱼ contributes the newly chosen diagonal.
All other products involve strictly earlier coefficients.
-/
noncomputable section
open Finset

namespace Helmholtz.Instability.OffAxis
variable {E : Type*} [AddCommGroup E] [Module ℂ E]

def row (B V : ℕ → Op E) (m : ℕ) :=
  ∑ i ∈ range (m+1), B (m-i) * V (i+1)

def Prepared (L : Submodule ℂ (Op E)) (Z : ℤ → Op E) (P Q : Op E)
    (X : Submodule ℂ E) (m : ℕ) (B V : ℕ → Op E) : Prop :=
  B 0 = 1 ∧ V 0 = 0 ∧ ∀ j : ℕ, j < m →
    Stencil L Z (j+1) (B (j+1)) ∧ V (j+1) ∈ L ∧ ((j+1)%2=1 → V (j+1)=0) ∧
    ∀ x ∈ X, bracket P (B (j+1)) x = (Q*B j) x - row B V j x

variable {L : Submodule ℂ (Op E)} {Z : ℤ → Op E} {P q Q : Op E}
  {X : Submodule ℂ E} {m D : ℕ} {B V : ℕ → Op E}

theorem row_stencil (hZ : PhaseLaw Z q) (hm : ClosedProducts L) (hq : q ∈ L)
    (h : Prepared L Z P (modulated Z q) X m B V) :
    Stencil L Z (m+1)
      (modulated Z q * B m - ∑ i ∈ range m, B (m-i)*V (i+1)) := by
  rw [sub_eq_add_neg]
  refine .add ?_ (.neg ?_)
  · cases m with
    | zero => rw [h.1,mul_one]; exact first_shift hq
    | succ m => exact shift_product hZ hm hq (h.2.2 m (by omega)).1
  · refine stencil_sum _ _ ?_
    intro i hi
    have hi' := mem_range.mp hi
    obtain ⟨_,hv,hodd,_⟩ := h.2.2 i hi'
    by_cases he : (i+1)%2=1
    · rw [hodd he,mul_zero]
      exact .zero
    · have hb : Stencil L Z (m-i) (B (m-i)) := by
        obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show m-i ≠ 0 by omega)
        rw [hn]
        exact (h.2.2 n (by omega)).1
      have hw := right_even_product hm hb hv (by omega : (i+1)%2=0)
      rw [show m-i+(i+1)=m+1 by omega] at hw
      exact hw

def extendAt (B : ℕ → Op E) (m : ℕ) (A : Op E) (i : ℕ) :=
  if i=m+1 then A else B i

theorem kept {i : ℕ} (hi : i ≤ m) (B : ℕ → Op E) (A : Op E) :
    extendAt B m A i = B i := if_neg (by omega)

theorem last (B : ℕ → Op E) (m : ℕ) (A : Op E) :
    extendAt B m A (m+1) = A := if_pos rfl

theorem row_kept {j : ℕ} (hj : j < m) (B V : ℕ → Op E) (A C : Op E) :
    row (extendAt B m A) (extendAt V m C) j = row B V j := by
  refine sum_congr rfl ?_
  intro i hi
  have hi' := mem_range.mp hi
  rw [kept (show j-i ≤ m by omega),kept (show i+1 ≤ m by omega)]

theorem row_extends (hB : B 0=1) (V : ℕ → Op E) (m : ℕ) (A C : Op E) :
    row (extendAt B m A) (extendAt V m C) m =
      (∑ i ∈ range m, B (m-i)*V (i+1)) + C := by
  rw [row,sum_range_succ,Nat.sub_self,kept (Nat.zero_le _),hB,last,one_mul]
  refine congrArg (· + C) (sum_congr rfl ?_)
  intro i hi
  have hi' := mem_range.mp hi
  rw [kept (show m-i ≤ m by omega),kept (show i+1 ≤ m by omega)]

theorem prepare_next (hZ : PhaseLaw Z q) (hm : ClosedProducts L) (hq : q ∈ L)
    (hinv : InvertibleModes L Z P X D) (hd : m < D)
    (h : Prepared L Z P (modulated Z q) X m B V) :
    ∃ B' V', Prepared L Z P (modulated Z q) X (m+1) B' V' := by
  obtain ⟨A,C,hA,hC,ho,he⟩ := split_zero hZ.1 hinv hd (row_stencil hZ hm hq h)
  refine ⟨extendAt B m A,extendAt V m C,(kept (Nat.zero_le _) _ _).trans h.1,
    (kept (Nat.zero_le _) _ _).trans h.2.1,?_⟩
  intro j hj
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hl|rfl
  · rw [kept (show j+1 ≤ m by omega),kept (show j+1 ≤ m by omega),
      kept hl.le,row_kept hl]
    exact h.2.2 j hl
  · rw [last,last,kept le_rfl,row_extends h.1]
    refine ⟨hA,hC,ho,?_⟩
    intro x hx
    rw [he x hx,LinearMap.sub_apply,LinearMap.add_apply]
    abel

/-- Coefficients exist without assuming the normal form or any
vanishing of an odd coefficient of the measured operator. -/
theorem prepare (hZ : PhaseLaw Z q) (hm : ClosedProducts L) (hq : q ∈ L)
    (hinv : InvertibleModes L Z P X D) :
    ∃ B V, Prepared L Z P (modulated Z q) X D B V := by
  suffices h : ∀ m : ℕ, m ≤ D → ∃ B V, Prepared L Z P (modulated Z q) X m B V from
    h D le_rfl
  intro m
  induction m with
  | zero => exact fun _ ↦ ⟨fun _ ↦ 1,fun _ ↦ 0,rfl,rfl,by simp⟩
  | succ m ih =>
    intro hd
    obtain ⟨B,V,h⟩ := ih (by omega)
    exact prepare_next hZ hm hq hinv hd h

#print axioms row_stencil
#print axioms kept
#print axioms last
#print axioms row_kept
#print axioms row_extends
#print axioms prepare_next
#print axioms prepare

end Helmholtz.Instability.OffAxis
end
