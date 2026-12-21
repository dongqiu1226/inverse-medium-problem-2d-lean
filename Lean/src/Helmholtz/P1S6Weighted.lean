import Helmholtz.P1S6Word

/-! Lemma 6.3, lines 2513–2555. Class C. Polynomial seminorms for standard order functions, with no momentum compactness assumption. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Weighted (w : Phase E → ℝ) (a : ℝ → Phase E → F) : Prop where
  nonneg : ∀ x, 0 ≤ w x
  smooth : ∀ N : ℝ, 1 ≤ N → ContDiff ℝ ∞ (a N)
  bound : ∀ n : ℕ, ∃ (C : ℝ) (L : ℕ), 1 ≤ C ∧ ∀ N : ℝ, 1 ≤ N →
    ∀ x : Phase E, |par x| ≤ (N^3)⁻¹ → ‖iteratedFDeriv ℝ n (a N) x‖ ≤ C*N^L*w x

namespace Weighted

variable {a d : ℝ → Phase E → F} {w v : Phase E → ℝ}

theorem trivial_iff : Weighted (fun _ => 1) a ↔ Moderate a := by
  constructor
  · intro h
    exact ⟨h.smooth,by simpa only [mul_one] using h.bound⟩
  · intro h
    exact ⟨fun _ => zero_le_one,h.smooth,by simpa only [mul_one] using h.bound⟩

theorem grow (ha : Weighted w a) (hv : ∀ x, w x ≤ v x) : Weighted v a := by
  refine ⟨fun x => (ha.nonneg x).trans (hv x),ha.smooth,fun n => ?_⟩
  obtain ⟨C,D,hC,h⟩ := ha.bound n
  exact ⟨C,D,hC,fun N hn x hx => (h N hn x hx).trans
    (mul_le_mul_of_nonneg_left (hv x)
      (mul_nonneg (zero_le_one.trans hC) (pow_nonneg (zero_le_one.trans hn) _)))⟩

theorem upto (ha : Weighted w a) (n : ℕ) :
    ∃ (C : ℝ) (L : ℕ), 1 ≤ C ∧ ∀ N : ℝ, 1 ≤ N →
      ∀ x : Phase E, |par x| ≤ (N^3)⁻¹ → ∀ i ≤ n,
        ‖iteratedFDeriv ℝ i (a N) x‖ ≤ C*N^L*w x := by
  induction n with
  | zero =>
    obtain ⟨C,L,hC,h⟩ := ha.bound 0
    exact ⟨C,L,hC,fun N hn x hx i hi => by
      obtain rfl : i = 0 := by omega
      exact h N hn x hx⟩
  | succ n ih =>
    obtain ⟨C,L,hC,h⟩ := ih
    obtain ⟨D,M,hD,g⟩ := ha.bound (n+1)
    refine ⟨C+D,max L M,by linarith,fun N hn x hx i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le hi with h'|h'
    · subst i
      rw [add_comm C D]
      exact (g N hn x hx).trans (mul_le_mul_of_nonneg_right
        (Moderate.enhance hD hC hn (le_max_right _ _)) (ha.nonneg x))
    exact (h N hn x hx i (by omega)).trans (mul_le_mul_of_nonneg_right
      (Moderate.enhance hC hD hn (le_max_left _ _)) (ha.nonneg x))

theorem add (ha : Weighted w a) (hd : Weighted w d) :
    Weighted w (fun N x => a N x + d N x) := by
  refine ⟨ha.nonneg,fun N h => (ha.smooth N h).add (hd.smooth N h),fun n => ?_⟩
  obtain ⟨C,L,hC,h⟩ := ha.bound n
  obtain ⟨D,M,hD,g⟩ := hd.bound n
  refine ⟨C+D,max L M,by linarith,fun N hn x hx => ?_⟩
  apply (add_bound (ha.smooth N hn) (hd.smooth N hn) (h N hn x hx) (g N hn x hx)).trans
  rw [← add_mul,add_mul C D]
  apply mul_le_mul_of_nonneg_right _ (ha.nonneg x)
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (le_max_left _ _))
    (zero_le_one.trans hC)) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (le_max_right _ _))
    (zero_le_one.trans hD))

#print axioms trivial_iff
#print axioms grow
#print axioms upto
#print axioms add
end Weighted
end Helmholtz.Instability.P1Flow

