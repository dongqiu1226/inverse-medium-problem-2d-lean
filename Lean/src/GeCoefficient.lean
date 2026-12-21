import TravelUniform

/-!
Appendix B.2, equations at lines 2953–2989. Classification C.
Finite complex-valued jets. Only coefficients through the declared order 
are compared. No complex extension of the phases is required.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

abbrev P := Polynomial ℂ

def Match (J : ℕ) (p q : P) : Prop := ∀ j ≤ J, p.coeff j = q.coeff j

def Vanish (n : ℕ) (p : P) : Prop := ∀ j < n, p.coeff j = 0

def package (J : ℕ) (a : ℕ → ℂ) : P :=
  ∑ i ∈ Finset.range (J+1), C (a i) * X^i

theorem coeff_product (p q : P) (j : ℕ) :
    (p*q).coeff j = ∑ i ∈ Finset.range (j+1), p.coeff i * q.coeff (j-i) := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_bij (fun a _ => a.1) ?_ ?_ ?_ ?_
  · intro a ha
    have he : a.1 + a.2 = j := by simpa using ha
    rw [Finset.mem_range]
    omega
  · intro a ha b hb h
    have he : a.1 + a.2 = j := by simpa using ha
    have hf : b.1 + b.2 = j := by simpa using hb
    exact Prod.ext h (by omega)
  · intro i hi
    have h : i ≤ j := by simpa using hi
    exact ⟨(i,j-i),by simp [Nat.add_sub_of_le h],rfl⟩
  · intro a ha
    have he : a.1 + a.2 = j := by simpa using ha
    rw [show j-a.1 = a.2 by omega]

theorem coeff_sum_fin {ι : Type*} (s : Finset ι) (f : ι → P) (j : ℕ) :
    (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp only [Finset.sum_insert ha,coeff_add,ih]

theorem coeff_package (J : ℕ) (a : ℕ → ℂ) {j : ℕ} (hj : j ≤ J) :
    (package J a).coeff j = a j := by
  rw [package,coeff_sum_fin,Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))]
  · simp [coeff_C_mul]
  · intro i _ hi
    simp [coeff_C_mul,coeff_X_pow,hi,Ne.symm hi]

theorem coeff_x_left (p : P) {i j : ℕ} (h : i ≤ j) :
    (X^i*p).coeff j = p.coeff (j-i) := by
  rw [coeff_product,Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
  · simp
  · intro k _ hk
    simp [coeff_X_pow,hk,Ne.symm hk]

theorem coeff_x_large (p : P) {i j : ℕ} (h : j < i) :
    (X^i*p).coeff j = 0 := by
  rw [coeff_product]
  refine Finset.sum_eq_zero ?_
  intro k hk
  have hk' := Finset.mem_range.mp hk
  simp [coeff_X_pow,show k ≠ i by omega,show i ≠ k by omega]

variable {J n m : ℕ} {p q r s : P}

theorem Match.refl (J : ℕ) (p : P) : Match J p p := fun _ _ => rfl

theorem Match.of_eq (h : p = q) : Match J p q := by
  subst q
  exact Match.refl _ _

theorem Match.symm (h : Match J p q) : Match J q p := fun j hj => (h j hj).symm

theorem Match.trans (h : Match J p q) (h' : Match J q r) : Match J p r :=
  fun j hj => (h j hj).trans (h' j hj)

theorem Match.lower (h : Match J p q) (hn : n ≤ J) : Match n p q :=
  fun j hj => h j (hj.trans hn)

theorem Match.add (h : Match J p q) (h' : Match J r s) : Match J (p+r) (q+s) := by
  intro j hj
  rw [coeff_add,coeff_add,h j hj,h' j hj]

theorem Match.sub (h : Match J p q) (h' : Match J r s) : Match J (p-r) (q-s) := by
  intro j hj
  rw [coeff_sub,coeff_sub,h j hj,h' j hj]

theorem Match.mul (h : Match J p q) (h' : Match J r s) : Match J (p*r) (q*s) := by
  intro j hj
  rw [coeff_product,coeff_product]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [h i (by omega),h' (j-i) (by omega)]

theorem Match.pow (h : Match J p q) (m : ℕ) : Match J (p^m) (q^m) := by
  induction m with
  | zero => simp only [pow_zero]; exact Match.refl _ _
  | succ m ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem match_sum {ι : Type*} (s : Finset ι) (f g : ι → P)
    (h : ∀ i ∈ s, Match J (f i) (g i)) : Match J (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro j hj
  rw [coeff_sum_fin,coeff_sum_fin]
  exact Finset.sum_congr rfl fun i hi => h i hi j hj

theorem vanishes_iff : Match J p q ↔ Vanish (J+1) (p-q) := by
  constructor
  · intro h j hj
    rw [coeff_sub,sub_eq_zero]
    exact h j (by omega)
  · intro h j hj
    have he := h j (by omega)
    rwa [coeff_sub,sub_eq_zero] at he

theorem Vanish.lower (h : Vanish n p) (hm : m ≤ n) : Vanish m p :=
  fun j hj => h j (hj.trans_le hm)

theorem Vanish.add (h : Vanish n p) (h' : Vanish n q) : Vanish n (p+q) := by
  intro j hj
  rw [coeff_add,h j hj,h' j hj,add_zero]

theorem Vanish.mul (h : Vanish n p) (h' : Vanish m q) : Vanish (n+m) (p*q) := by
  intro j hj
  rw [coeff_product]
  refine Finset.sum_eq_zero ?_
  intro i hi
  rcases lt_or_ge i n with hi'|hi'
  · rw [h i hi',zero_mul]
  · have h₀ := Finset.mem_range.mp hi
    rw [h' (j-i) (by omega),mul_zero]

theorem Vanish.mul_left (h : Vanish n p) (q : P) : Vanish n (q*p) := by
  simpa only [zero_add] using (show Vanish 0 q from fun _ ht => (Nat.not_lt_zero _ ht).elim).mul h

theorem Vanish.mul_right (h : Vanish n p) (q : P) : Vanish n (p*q) := by
  rw [mul_comm]
  exact h.mul_left q

theorem Vanish.power (h : Vanish 1 p) (n : ℕ) : Vanish n (p^n) := by
  induction n with
  | zero => exact fun _ ht => (Nat.not_lt_zero _ ht).elim
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem vanishing_x (n : ℕ) : Vanish n (X^n) := by
  intro j hj
  simp [coeff_X_pow,show j ≠ n by omega,show n ≠ j by omega]

theorem coeff_mul_first (hp : Vanish n p) (q : P) :
    (p*q).coeff n = p.coeff n * q.coeff 0 := by
  rw [coeff_product,Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (by omega))]
  · rw [Nat.sub_self]
  · intro i hi h
    have hi' := Finset.mem_range.mp hi
    rw [hp i (by omega),zero_mul]

theorem coeff_mul_first_right (hp : Vanish n p) (q : P) :
    (q*p).coeff n = q.coeff 0 * p.coeff n := by
  rw [mul_comm,coeff_mul_first hp,mul_comm]

#print axioms coeff_product
#print axioms coeff_sum_fin
#print axioms coeff_package
#print axioms coeff_x_left
#print axioms coeff_x_large
#print axioms Match.refl
#print axioms Match.of_eq
#print axioms Match.symm
#print axioms Match.trans
#print axioms Match.lower
#print axioms Match.add
#print axioms Match.sub
#print axioms Match.mul
#print axioms Match.pow
#print axioms match_sum
#print axioms vanishes_iff
#print axioms Vanish.lower
#print axioms Vanish.add
#print axioms Vanish.mul
#print axioms Vanish.mul_left
#print axioms Vanish.mul_right
#print axioms Vanish.power
#print axioms vanishing_x
#print axioms coeff_mul_first
#print axioms coeff_mul_first_right
end Helmholtz.Concentration.BTwo.Ge
end
