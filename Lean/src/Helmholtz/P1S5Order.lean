import Helmholtz.P1S5Rows

/-!
Class C. Lemma 5.9, source/main.tex 3183–3198.
Products whose total order exceeds J are discarded coefficientwise.
The increments in the angle and momentum both start at order one.
-/
noncomputable section
namespace Helmholtz.P1S5Taylor
open Polynomial Helmholtz.Concentration
set_option maxHeartbeats 1250000

def Starts (n : ℕ) (p : ℂ[X]) := ∀ i < n, p.coeff i = 0

variable {p q : ℂ[X]} {n m J : ℕ}

theorem Starts.one (hp : p.coeff 0 = 0) : Starts 1 p := by
  intro i hi
  rwa [show i=0 by omega]

theorem Starts.mul (hp : Starts n p) (hq : Starts m q) : Starts (n+m) (p*q) := by
  intro j hj
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i,l⟩ hil
  have he : i+l=j := by simpa using hil
  change p.coeff i * q.coeff l = 0
  by_cases hi : i<n
  · rw [hp i hi,zero_mul]
  rw [hq l (by omega),mul_zero]

theorem Starts.pow (hp : Starts 1 p) (n : ℕ) : Starts n (p^n) := by
  induction n with
  | zero => exact fun _ h => False.elim (by omega)
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hp

theorem Starts.zero (hp : Starts n p) (hn : J < n) : Same J p 0 := by
  intro i hi
  rw [coeff_zero,hp i (by omega)]

theorem discard (hp : Starts 1 p) (hq : Starts 1 q) (h : J < n+m) (w : ℂ[X]) :
    Same J (w * p^n * q^m) 0 := by
  rw [mul_assoc]
  exact (((hp.pow n).mul (hq.pow m)).zero h).zero_mul w

theorem curve_zero (J : ℕ) (a u : ℕ → ℂ) : (curve J a u).coeff 0 = u 0 := by
  rw [← evaluate_single,evaluate_coeff (Nat.zero_le J)]
  simp [single]

theorem raise_start (J : ℕ) (a : ℕ → ℂ) (f : Rows) :
    Starts 1 (evaluate J a (raise f)) := by
  apply Starts.one
  rw [evaluate_raise J a f 0 (Nat.zero_le _),coeff_X_mul_zero]

#print axioms Starts.one
#print axioms Starts.mul
#print axioms Starts.pow
#print axioms Starts.zero
#print axioms discard
#print axioms curve_zero
#print axioms raise_start
end Helmholtz.P1S5Taylor
end
