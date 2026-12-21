import Helmholtz.P1TaylorFlow

/-!
Class C. Lemma 5.9, source/main.tex 3183–3198.
Arithmetic modulo λ^(J+1) using coefficient equality. None of these
operations needs an infinite power series or an analytic extension.
-/
noncomputable section
namespace Helmholtz.P1S5Taylor
open Polynomial Helmholtz.Concentration Helmholtz.P1Flow
set_option maxHeartbeats 1100000

def Same (J : ℕ) (p q : ℂ[X]) := ∀ j ≤ J, p.coeff j = q.coeff j

variable {J : ℕ} {p q r t : ℂ[X]}

@[refl] theorem Same.refl (p : ℂ[X]) : Same J p p := fun _ _ => rfl

theorem Same.symm (h : Same J p q) : Same J q p := fun _ hj => (h _ hj).symm

theorem Same.trans (h : Same J p q) (g : Same J q r) : Same J p r :=
  fun _ hj => (h _ hj).trans (g _ hj)

theorem Same.add (h : Same J p q) (g : Same J r t) : Same J (p+r) (q+t) := by
  intro j hj
  rw [coeff_add,coeff_add,h _ hj,g _ hj]

theorem Same.sub (h : Same J p q) (g : Same J r t) : Same J (p-r) (q-t) := by
  intro j hj
  rw [coeff_sub,coeff_sub,h _ hj,g _ hj]

theorem Same.mul (h : Same J p q) (g : Same J r t) : Same J (p*r) (q*t) := by
  intro j hj
  rw [coeff_mul,coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ hab
  have he : a+b=j := by simpa using hab
  exact congrArg₂ (· * ·) (h a (by omega)) (g b (by omega))

theorem Same.pow (h : Same J p q) (n : ℕ) : Same J (p^n) (q^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .refl _
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul h

theorem Same.sum {ι : Type*} {A B : ι → ℂ[X]} {S : Finset ι}
    (h : ∀ i ∈ S, Same J (A i) (B i)) :
    Same J (∑ i ∈ S, A i) (∑ i ∈ S, B i) := by
  intro j hj
  rw [Polynomial.finsetSum_coeff,Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl (fun i hi => h i hi j hj)

theorem Same.zero_mul (h : Same J p 0) (q : ℂ[X]) : Same J (q*p) 0 := by
  simpa only [mul_zero] using (Same.refl q).mul h

theorem angle_vanish (J : ℕ) (a : ℕ → ℂ) {k : ℕ} (hk : J < k) :
    Same J ((correction J a)^k) 0 := by
  intro j hj
  rw [coeff_zero,lower_vanish J a (hj.trans_lt hk)]

theorem triangle {R : Type*} [AddCommMonoid R] (f : ℕ → ℕ → R) (N : ℕ) :
    (∑ i ∈ Finset.range (N+1), ∑ j ∈ Finset.range (N-i+1), f i j) =
      ∑ n ∈ Finset.range (N+1), ∑ i ∈ Finset.range (n+1), f i (n-i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ
      (fun n => ∑ i ∈ Finset.range (n+1), f i (n-i)),
      Finset.sum_range_succ (fun i => f i (N+1-i))]
    rw [← ih,Nat.sub_self,Finset.sum_range_one,← add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    replace hi := Finset.mem_range.mp hi
    rw [show N+1-i=N-i+1 by omega,Finset.sum_range_succ]

#print axioms Same.refl
#print axioms Same.symm
#print axioms Same.trans
#print axioms Same.add
#print axioms Same.sub
#print axioms Same.mul
#print axioms Same.pow
#print axioms Same.sum
#print axioms Same.zero_mul
#print axioms angle_vanish
#print axioms triangle
end Helmholtz.P1S5Taylor
end
