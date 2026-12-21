import Helmholtz.P1S6Confinement

/-! Lemma 6.3, lines 2513–2555. Class C. Derivatives of the principal symbol on a fixed energy shell. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

omit [FiniteDimensional ℝ E] in
theorem p_smooth {N : ℝ} (hn : 1 ≤ N) : ContDiff ℝ ∞ (M.p N) :=
  square_smooth.sub (M.moderate_index.smooth N hn)

theorem p_bound (n : ℕ) :
    ∃ (C : ℝ) (L : ℕ), 1 ≤ C ∧ ∀ N : ℝ, 1 ≤ N →
      ∀ x : Phase E, |par x| ≤ (N^3)⁻¹ → |M.p N x| ≤ 1 →
        ‖iteratedFDeriv ℝ n (M.p N) x‖ ≤ C*N^L := by
  obtain ⟨B,hB⟩ := M.cap
  obtain ⟨A,hA,ha⟩ := square_bound (E:=E) B n
  obtain ⟨C,L,hC,h⟩ := M.moderate_index.neg.bound n
  refine ⟨A+C,L,by linarith,fun N hn x hx hp => ?_⟩
  have hh : M.p N = fun y => square y + -M.index N y := by
    funext y
    exact sub_eq_add_neg _ _
  rw [hh,add_mul]
  have hv := h N hn x hx
  exact (add_bound square_smooth (M.moderate_index.neg.smooth N hn)
    (ha x (hB N hn x hx hp)) hv).trans
      (add_le_add (le_mul_of_one_le_right (zero_le_one.trans hA) (one_le_pow₀ hn)) le_rfl)

theorem p_upto (n : ℕ) :
    ∃ (C : ℝ) (L : ℕ), 1 ≤ C ∧ ∀ N : ℝ, 1 ≤ N →
      ∀ x : Phase E, |par x| ≤ (N^3)⁻¹ → |M.p N x| ≤ 1 →
      ∀ i ≤ n, ‖iteratedFDeriv ℝ i (M.p N) x‖ ≤ C*N^L := by
  induction n with
  | zero =>
    obtain ⟨C,L,hC,h⟩ := M.p_bound 0
    exact ⟨C,L,hC,fun N hn x hx hp i hi => by
      obtain rfl : i = 0 := by omega
      exact h N hn x hx hp⟩
  | succ n ih =>
    obtain ⟨C,L,hC,h⟩ := ih
    obtain ⟨D,R,hD,g⟩ := M.p_bound (n+1)
    refine ⟨C+D,max L R,by linarith,fun N hn x hx hp i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le hi with h'|h'
    · subst i
      rw [add_comm C D]
      exact (g N hn x hx hp).trans (Moderate.enhance hD hC hn (le_max_right _ _))
    exact (h N hn x hx hp i (by omega)).trans (Moderate.enhance hC hD hn (le_max_left _ _))

#print axioms p_smooth
#print axioms p_bound
#print axioms p_upto
end Model
end Helmholtz.Instability.P1Flow

