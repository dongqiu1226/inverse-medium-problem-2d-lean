import Helmholtz.P1SeriesDerivative

/-!
Class C. Lemma 5.9, source/main.tex 3183–3198.
Angular substitution and its exact chain rule at finite order.
-/
noncomputable section
namespace Helmholtz.P1Flow
open Polynomial Helmholtz.Concentration
set_option maxHeartbeats 900000

def compose (N : ℕ) (U : ℕ → ℂ[X]) (a : ℂ[X]) : ℂ[X] :=
  ∑ n ∈ Finset.range (N+1), U n * a^n

def shift (U : ℕ → ℂ[X]) (n : ℕ) := U (n+1) * ((n:ℂ[X])+1)

theorem JetDeriv.compose_rule {A : ℝ → ℂ[X]} {B : ℂ[X]}
    {U : ℝ → ℕ → ℂ[X]} {V : ℕ → ℂ[X]} {s : ℝ} {J : ℕ}
    (ha : JetDeriv A B s) (hu : ∀ n ≤ J+1, JetDeriv (fun t => U t n) (V n) s) :
    JetDeriv (fun t => compose (J+1) (U t) (A t))
      (compose (J+1) V (A s) + compose J (shift (U s)) (A s) * B) s := by
  have h := JetDeriv.sum (S := Finset.range (J+1+1))
    (fun n hn => (hu n (Nat.le_of_lt_succ (Finset.mem_range.mp hn))).mul (ha.pow n))
  rw [Finset.sum_add_distrib] at h
  have hs : (∑ n ∈ Finset.range (J+1+1),
      U s n * ((n:ℂ[X])*A s^(n-1)*B)) = compose J (shift (U s)) (A s) * B := by
    rw [Finset.sum_range_succ',compose,Finset.sum_mul]
    simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero,Nat.succ_sub_one,Nat.cast_succ,shift]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [hs] at h
  exact h

theorem lower_vanish (J : ℕ) (a : ℕ → ℂ) {n k : ℕ} (h : k < n) :
    ((correction J a)^n).coeff k = 0 := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [pow_succ,coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨r,s⟩ hrs
    have he : r+s = k := by simpa using hrs
    by_cases hs : s = 0
    · simp only [hs,correction_zero,mul_zero]
    rw [ih (show r < n by omega),zero_mul]

/-- The coefficient at order j only uses angular powers ≤ j-i
in the part of order i. -/
theorem compose_coeff {J N j : ℕ} (hj : j ≤ N) (U : ℕ → ℂ[X]) (a : ℕ → ℂ) :
    (compose N U (correction J a)).coeff j =
      ∑ i ∈ Finset.range (j+1), ∑ n ∈ Finset.range (j-i+1),
        (U n).coeff i * ((correction J a)^n).coeff (j-i) := by
  simp only [compose,Polynomial.finsetSum_coeff,Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega : j-i+1 ≤ N+1))
  intro n _ hn
  rw [lower_vanish J a (show j-i < n by simp only [Finset.mem_range] at hn; omega),mul_zero]

def taylor (J : ℕ) (f : ℕ → ℕ → ℂ) (n : ℕ) :=
  ∑ i ∈ Finset.range (J+1), C (f i n / (n.factorial:ℂ)) * X^i

theorem taylor_coeff {J i : ℕ} (hi : i ≤ J) (f : ℕ → ℕ → ℂ) (n : ℕ) :
    (taylor J f n).coeff i = f i n / (n.factorial:ℂ) := by
  rw [taylor,Polynomial.finsetSum_coeff,Finset.sum_eq_single_of_mem i
    (Finset.mem_range.mpr (show i < J+1 by omega))]
  · simp
  intro l _ hl
  rw [coeff_C_mul_X_pow,if_neg (by omega)]

theorem taylor_shift (J : ℕ) (f : ℕ → ℕ → ℂ) :
    shift (taylor J f) = taylor J (fun i n => f i (n+1)) := by
  funext n
  rw [shift,taylor,taylor,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have h : f i (n+1) / ((n+1).factorial:ℂ) * ((n:ℂ)+1) =
      f i (n+1) / (n.factorial:ℂ) := by
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    have h₁ : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    have h₂ : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp
  rw [mul_right_comm,← map_natCast (Polynomial.C : ℂ →+* ℂ[X]),← map_one C,← map_add,← map_mul,h]

#print axioms JetDeriv.compose_rule
#print axioms lower_vanish
#print axioms compose_coeff
#print axioms taylor_coeff
#print axioms taylor_shift
end Helmholtz.P1Flow
end
