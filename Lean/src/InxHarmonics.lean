import Mathlib

/-!
TeX 2365–2375, Lemma 6.2. Algebra on the space of polynomially
bounded families modulo rapid errors. No commutation of the localized
operators with each other is assumed. Only the multiplier q commutes
with a harmonic, and multiplication by Q uses its two shifts.
-/
noncomputable section
open Finset

namespace Helmholtz.Instability.OffAxis

abbrev Op (E : Type*) [AddCommGroup E] [Module ℂ E] := Module.End ℂ E
variable {E : Type*} [AddCommGroup E] [Module ℂ E]

def Allowed (j : ℕ) (a : ℤ) : Prop :=
  ∃ p q : ℕ, p+q=j ∧ a=(p:ℤ)-q

theorem shifts {j : ℕ} {a : ℤ} (h : Allowed j a) :
    Allowed (j+1) (a+1) ∧ Allowed (j+1) (a-1) := by
  obtain ⟨p,q,h,h'⟩ := h
  exact ⟨⟨p+1,q,by omega,by omega⟩,⟨p,q+1,by omega,by omega⟩⟩

theorem parity {j : ℕ} {a : ℤ} (h : Allowed j a) :
    a.natAbs ≤ j ∧ (a=0 → j%2=0) := by
  obtain ⟨p,q,h,h'⟩ := h
  omega

theorem pad {j k : ℕ} {a : ℤ} (h : Allowed j a) (hk : k%2=0) :
    Allowed (j+k) a := by
  obtain ⟨p,q,h,h'⟩ := h
  exact ⟨p+k/2,q+k/2,by omega,by omega⟩

def ClosedProducts (L : Submodule ℂ (Op E)) : Prop :=
  ∀ A ∈ L, ∀ B ∈ L, A * B ∈ L

def modulated (Z : ℤ → Op E) (q : Op E) := Z 1 * q + Z (-1) * q

def PhaseLaw (Z : ℤ → Op E) (q : Op E) : Prop :=
  Z 0 = 1 ∧ (∀ a b : ℤ, Z a * Z b = Z (a+b)) ∧ (∀ a, q * Z a = Z a * q)

/-- Finite signed sums, stored as expression trees. Independent
harmonics need not be linearly independent in the quotient. -/
inductive Stencil (L : Submodule ℂ (Op E)) (Z : ℤ → Op E) (j : ℕ) :
    Op E → Prop
  | zero : Stencil L Z j 0
  | atom {a : ℤ} {A : Op E} : Allowed j a → A ∈ L → Stencil L Z j (Z a * A)
  | add {A B : Op E} : Stencil L Z j A → Stencil L Z j B → Stencil L Z j (A+B)
  | neg {A : Op E} : Stencil L Z j A → Stencil L Z j (-A)

variable {L : Submodule ℂ (Op E)} {Z : ℤ → Op E} {q A B : Op E} {j k : ℕ}

theorem first_shift (hq : q ∈ L) : Stencil L Z 1 (modulated Z q) :=
  .add (.atom ⟨1,0,rfl,by decide⟩ hq) (.atom ⟨0,1,rfl,by decide⟩ hq)

theorem shift_product (hZ : PhaseLaw Z q) (hm : ClosedProducts L) (hq : q ∈ L)
    (h : Stencil L Z j A) : Stencil L Z (j+1) (modulated Z q * A) := by
  induction h with
  | zero => rw [mul_zero]; exact .zero
  | add _ _ ha hb => rw [mul_add]; exact .add ha hb
  | neg _ ha => rw [mul_neg]; exact .neg ha
  | @atom a T ha hT =>
    have hf (b : ℤ) : Z b * q * (Z a * T) = Z (a+b) * (q*T) := by
      rw [← mul_assoc _ (Z a) T,mul_assoc (Z b) q,hZ.2.2,← mul_assoc,
        hZ.2.1,add_comm b a,mul_assoc]
    rw [modulated,add_mul,hf,hf,← sub_eq_add_neg]
    exact .add (.atom (shifts ha).1 (hm q hq T hT)) (.atom (shifts ha).2 (hm q hq T hT))

theorem right_even_product (hm : ClosedProducts L) (h : Stencil L Z j A)
    (hb : B ∈ L) (hk : k%2=0) : Stencil L Z (j+k) (A*B) := by
  induction h with
  | zero => rw [zero_mul]; exact .zero
  | add _ _ ha hc => rw [add_mul]; exact .add ha hc
  | neg _ ha => rw [neg_mul]; exact .neg ha
  | @atom a T ha ht =>
    rw [mul_assoc]
    exact .atom (pad ha hk) (hm _ ht _ hb)

theorem stencil_sum (s : Finset ℕ) (F : ℕ → Op E)
    (hf : ∀ i ∈ s, Stencil L Z j (F i)) :
    Stencil L Z j (∑ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact .add (hf i (mem_insert_self _ _))
      (ih fun n hn ↦ hf n (mem_insert.mpr (Or.inr hn)))

def bracket (P A : Op E) := P*A - A*P

/-- A localized commutator solver is needed only at nonzero harmonics.
This is an intermediate target, not an external mathematical result. -/
def InvertibleModes (L : Submodule ℂ (Op E)) (Z : ℤ → Op E)
    (P : Op E) (X : Submodule ℂ E) (D : ℕ) : Prop :=
  ∀ a : ℤ, a ≠ 0 → a.natAbs ≤ D → ∀ A ∈ L,
    ∃ B ∈ L, ∀ x ∈ X, bracket P (Z a * B) x = (Z a * A) x

theorem split_zero {P : Op E} {X : Submodule ℂ E} {D : ℕ}
    (h₀ : Z 0 = 1) (hinv : InvertibleModes L Z P X D)
    (hj : j ≤ D) (h : Stencil L Z j A) :
    ∃ B C : Op E, Stencil L Z j B ∧ C ∈ L ∧ (j%2=1 → C=0) ∧
      ∀ x ∈ X, bracket P B x = A x - C x := by
  induction h with
  | zero => exact ⟨0,0,.zero,L.zero_mem,fun _ ↦ rfl,by simp [bracket]⟩
  | @atom a A ha hA =>
    by_cases h : a = 0
    · refine ⟨0,A,.zero,hA,?_,?_⟩
      · intro hodd
        have := (parity ha).2 h
        omega
      · simp [bracket,h,h₀]
    · obtain ⟨B,hB,he⟩ := hinv a h ((parity ha).1.trans hj) A hA
      exact ⟨Z a * B,0,.atom ha hB,L.zero_mem,fun _ ↦ rfl,fun x hx ↦ by simpa using he x hx⟩
  | add _ _ ha hb =>
    obtain ⟨C,U,hC,hU,hu,he⟩ := ha
    obtain ⟨D,V,hD,hV,hv,hf⟩ := hb
    refine ⟨C+D,U+V,.add hC hD,L.add_mem hU hV,fun h ↦ by rw [hu h,hv h,zero_add],?_⟩
    intro x hx
    have hadd : bracket P (C+D) = bracket P C + bracket P D := by
      unfold bracket
      rw [mul_add,add_mul]
      abel
    rw [hadd,LinearMap.add_apply,he x hx,hf x hx,LinearMap.add_apply,LinearMap.add_apply]
    abel
  | neg _ ha =>
    obtain ⟨C,U,hC,hU,hu,he⟩ := ha
    refine ⟨-C,-U,.neg hC,L.neg_mem hU,fun h ↦ by rw [hu h,neg_zero],?_⟩
    intro x hx
    have hneg : bracket P (-C) = - bracket P C := by
      unfold bracket
      rw [mul_neg,neg_mul]
      abel
    rw [hneg,LinearMap.neg_apply,he x hx,LinearMap.neg_apply,LinearMap.neg_apply]
    abel

#print axioms shifts
#print axioms parity
#print axioms pad
#print axioms first_shift
#print axioms shift_product
#print axioms right_even_product
#print axioms stencil_sum
#print axioms split_zero

end Helmholtz.Instability.OffAxis
end
