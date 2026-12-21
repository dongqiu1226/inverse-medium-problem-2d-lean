import Helmholtz.P1S5Substitute

/-!
Class C. Lemma 5.9, source/main.tex 3183–3198.
An angle-only coefficient occupies the first row. The positive
powers of λ are stored starting at the second row.
-/
noncomputable section
namespace Helmholtz.P1S5Taylor
open Polynomial Helmholtz.Concentration Helmholtz.P1Flow
set_option maxHeartbeats 1400000

def single (u : ℕ → ℂ) : Rows := fun i r => if i=0 then u r else 0
def raise (f : Rows) : Rows
  | 0, _ => 0
  | i+1, r => f i r
def curve (J : ℕ) (a u : ℕ → ℂ) :=
  ∑ r ∈ Finset.range (J+1), C (u r / r.factorial) * (correction J a)^r

theorem evaluate_single (J : ℕ) (a u : ℕ → ℂ) :
    evaluate J a (single u) = curve J a u := by
  unfold evaluate compose curve
  apply Finset.sum_congr rfl
  intro r _
  rw [P1Flow.taylor,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · simp [single]
  intro b _ hb
  simp [single,hb]

theorem evaluate_raise (J : ℕ) (a : ℕ → ℂ) (f : Rows) :
    Same J (evaluate J a (raise f)) (X * evaluate J a f) := by
  intro j hj
  cases j with
  | zero =>
    rw [evaluate_coeff hj]
    simp [raise]
  | succ j =>
    rw [coeff_X_mul,evaluate_coeff (by omega : j ≤ J),evaluate_coeff hj,
      Finset.sum_range_succ']
    simp only [raise,zero_div,zero_mul,Finset.sum_const_zero,add_zero,Nat.succ_sub_succ_eq_sub]

theorem evaluate_unit (J : ℕ) (a : ℕ → ℂ) (c : ℂ) :
    evaluate J a (fun i l => if i=0 ∧ l=0 then c else 0) = C c := by
  have he : (fun i l : ℕ => if i=0 ∧ l=0 then c else 0) =
      single (fun l => if l=0 then c else 0) := by
    funext i l
    by_cases hi : i=0 <;> simp [single,hi]
  rw [he,evaluate_single,curve,Finset.sum_eq_single_of_mem 0
    (Finset.mem_range.mpr (by omega))]
  · simp
  intro r _ hr
  simp [hr]

theorem multiply_single (u : ℕ → ℂ) (f : Rows) (n r : ℕ) :
    multiply (single u) f n r =
      ∑ l ∈ Finset.range (r+1), (r.choose l:ℂ)*u l*f n (r-l) := by
  rw [multiply,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · simp [single]
  intro i _ hi
  simp [single,hi]

theorem multiply_raise (f g : Rows) (n r : ℕ) :
    multiply (raise f) g n r =
      ∑ i ∈ Finset.range n, ∑ l ∈ Finset.range (r+1),
        (r.choose l:ℂ)*f i l*g (n-(i+1)) (r-l) := by
  rw [multiply,Finset.sum_range_succ']
  simp [raise]

#print axioms evaluate_single
#print axioms evaluate_raise
#print axioms evaluate_unit
#print axioms multiply_single
#print axioms multiply_raise
end Helmholtz.P1S5Taylor
end
