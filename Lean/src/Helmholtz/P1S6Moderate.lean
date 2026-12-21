import Helmholtz.P1S6Coordinates

/-! Lemma 6.3, lines 2513–2555. Class C. Polynomial seminorms on the parameter slab. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Moderate (a : ℝ → Phase E → F) : Prop where
  smooth : ∀ N : ℝ, 1 ≤ N → ContDiff ℝ ∞ (a N)
  bound : ∀ n : ℕ, ∃ (C : ℝ) (L : ℕ), 1 ≤ C ∧ ∀ N : ℝ, 1 ≤ N →
    ∀ x : Phase E, |par x| ≤ (N^3)⁻¹ → ‖iteratedFDeriv ℝ n (a N) x‖ ≤ C*N^L

namespace Moderate

variable {a d : ℝ → Phase E → F}

theorem enhance {C D N : ℝ} {L M : ℕ} (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hN : 1 ≤ N) (hm : L ≤ M) :
    C*N^L ≤ (C+D)*N^M :=
  mul_le_mul (le_add_of_nonneg_right (zero_le_one.trans hD)) (pow_le_pow_right₀ hN hm)
    (pow_nonneg (zero_le_one.trans hN) _) (by linarith)

theorem upto (ha : Moderate a) (n : ℕ) :
    ∃ (C : ℝ) (L : ℕ), 1 ≤ C ∧ ∀ N : ℝ, 1 ≤ N →
      ∀ x : Phase E, |par x| ≤ (N^3)⁻¹ → ∀ i ≤ n, ‖iteratedFDeriv ℝ i (a N) x‖ ≤ C*N^L := by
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
      exact (g N hn x hx).trans (enhance hD hC hn (le_max_right _ _))
    exact (h N hn x hx i (by omega)).trans (enhance hC hD hn (le_max_left _ _))

theorem add (ha : Moderate a) (hd : Moderate d) :
    Moderate (fun N x => a N x + d N x) := by
  refine ⟨fun N h => (ha.smooth N h).add (hd.smooth N h),fun n => ?_⟩
  obtain ⟨C,L,hC,h⟩ := ha.bound n
  obtain ⟨D,M,hD,g⟩ := hd.bound n
  refine ⟨C+D,max L M,by linarith,fun N hn x hx => ?_⟩
  apply (add_bound (ha.smooth N hn) (hd.smooth N hn) (h N hn x hx) (g N hn x hx)).trans
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (le_max_left _ _))
    (zero_le_one.trans hC)) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (le_max_right _ _))
    (zero_le_one.trans hD))

#print axioms enhance
#print axioms upto
#print axioms add
end Moderate
end Helmholtz.Instability.P1Flow

