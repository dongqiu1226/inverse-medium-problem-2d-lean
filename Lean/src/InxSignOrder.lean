import InxOffAxis

/-!
TeX 2254–2276 and 2469–2481. Apply the sign recursion directly
to the noncommuting repeated-visit and transfer operators on Taylor
coefficients. This avoids a dependence on converting the physical
coefficient array to an enumeration of words.
-/
noncomputable section

namespace Helmholtz.Instability.PatchChain
open Helmholtz.Instability.OffAxis

abbrev Stream (W : Type*) := ℕ → W × W
variable {W : Type*} [AddCommGroup W] [Module ℂ W]

def Silent (n : ℕ) (x : Stream W) := ∀ i < n, x i=0
def Raises (m : ℕ) (A : Op (Stream W)) :=
  ∀ (n : ℕ) (x : Stream W), Silent n x → Silent (n+m) (A x)

variable {m p r : ℕ} {A B : Op (Stream W)}

theorem Raises.weaken (h : Raises m A) (hp : p ≤ m) : Raises p A :=
  fun n x hx i hi ↦ h n x hx i (by omega)

theorem Raises.add (h : Raises m A) (h' : Raises m B) : Raises m (A+B) := by
  intro n x hx i hi
  rw [LinearMap.add_apply,Pi.add_apply,h _ _ hx i hi,h' _ _ hx i hi,add_zero]

theorem Raises.sub (h : Raises m A) (h' : Raises m B) : Raises m (A-B) := by
  intro n x hx i hi
  rw [LinearMap.sub_apply,Pi.sub_apply,h _ _ hx i hi,h' _ _ hx i hi,sub_self]

theorem Raises.mul (h : Raises m A) (h' : Raises p B) : Raises (m+p) (A*B) := by
  intro n x hx i hi
  exact h (n+p) (B x) (h' n x hx) i (by omega)

theorem twice_zero {V : Type*} [AddCommGroup V] [Module ℂ V] {x : V}
    (h : x+x=0) : x=0 := by
  have he : (2:ℂ) • x=0 := by rw [two_smul,h]
  calc
    x = (2:ℂ)⁻¹ • ((2:ℂ) • x) := (inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0) x).symm
    _ = 0 := by rw [he,smul_zero]

theorem undouble (h : Raises m (A+A)) : Raises m A := by
  intro n x hx i hi
  have he := h n x hx i hi
  rw [LinearMap.add_apply,Pi.add_apply] at he
  exact twice_zero he

def Balanced (r : ℕ) (A B : Op (Stream W)) :=
  Raises 1 (A-1) ∧ Raises 1 (B-1) ∧ Raises 2 (A+B-(1+1)) ∧ Raises (2*r+1) (A-B)

theorem product_first (ha : Raises 1 (A-1)) (hb : Raises 1 (B-1)) :
    Raises 1 (A*B-1) := by
  rw [show A*B-1=(A-1)*(B-1)+(A-1)+(B-1) by simp only [sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one]; abel]
  exact (((ha.mul hb).weaken (by decide : 1 ≤ 1+1)).add ha).add hb

theorem Balanced.next (h : Balanced r A B) : Balanced (r+1) (B*A) (A*B) := by
  obtain ⟨ha,hb,hs,hd⟩ := h
  refine ⟨product_first hb ha,product_first ha hb,?_,?_⟩
  · rw [show B*A+A*B-(1+1) =
      (B-1)*(A-1)+(A-1)*(B-1)+(A+B-(1+1))+(A+B-(1+1)) by simp only [sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one]; abel]
    exact (((hb.mul ha).add (ha.mul hb)).add hs).add hs
  · have h₁ := hs.mul hd
    have h₂ := hd.mul hs
    rw [show 2+(2*r+1) = 2*(r+1)+1 by omega] at h₁
    rw [show 2*r+1+2 = 2*(r+1)+1 by omega] at h₂
    apply undouble
    rw [show (B*A-A*B)+(B*A-A*B) =
      (A+B-(1+1))*(A-B)-(A-B)*(A+B-(1+1)) by simp only [sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one]; abel]
    exact h₁.sub h₂

def fold (T : ℂ → Op (Stream W)) : ℕ → ℂ → Op (Stream W)
  | 0,s => T s
  | r+1,s => fold T r (-s) * fold T r s

theorem recursive_order (T : ℂ → Op (Stream W))
    (h : ∀ s, Balanced 0 (T s) (T (-s))) (r : ℕ) (s : ℂ) :
    Balanced r (fold T r s) (fold T r (-s)) := by
  induction r with
  | zero => exact h _
  | succ r ih =>
    rw [fold,fold,neg_neg]
    exact ih.next

#print axioms Raises.weaken
#print axioms Raises.add
#print axioms Raises.sub
#print axioms Raises.mul
#print axioms twice_zero
#print axioms undouble
#print axioms product_first
#print axioms Balanced.next
#print axioms recursive_order

end Helmholtz.Instability.PatchChain
end
