import Helmholtz.P1S6Model

/-! Lemma 6.3, lines 2513–2555. Class C. Uniform all-order derivative bounds for the actual flow on the unscaled parameter slab. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

theorem phase_jet (n : ℕ) (T : ℝ) :
    ∃ (C : ℝ) (L : ℕ), 1 ≤ C ∧ ∀ lee : LeeFlow (Phase E), ∀ N : ℝ, 1 ≤ N →
      ∀ x : Phase E, |par x| ≤ (N^3)⁻¹ → ∀ t ∈ Icc 0 T, ∀ i, 1 ≤ i → i ≤ n →
        ‖iteratedFDeriv ℝ i (M.Φ lee N t) x‖ ≤ (C*N^L)^i := by
  obtain ⟨A,hA,d,h⟩ := hamilton_flow (J:=riesz E) riesz_le M.norm M.sr M.cr M.sc M.cc T n
  let B := ‖embed (E:=E)‖ * A + ‖fixedPar (E:=E)‖
  refine ⟨max 1 B,d,le_max_left _ _,fun l N hn x hx t ht i hi hi' => ?_⟩
  have hp := one_le_pow₀ (n:=d) hn
  have hq := one_le_mul_of_one_le_of_one_le (le_max_left 1 B) hp
  apply le_trans _ (le_self_pow₀ hq (by omega : i ≠ 0))
  have hg := h N hn (M.orbit l N) (M.smooth l N) (M.initial l N) (M.equation l N)
    x hx t ht i hi hi'
  cases i with
  | zero => omega
  | succ j =>
    apply (extend_diff (M.smooth l N) t x j).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 1 B) (zero_le_one.trans hp))
    unfold B
    rw [add_mul,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left hg (norm_nonneg (embed (E:=E))))
      (le_mul_of_one_le_right (norm_nonneg (fixedPar (E:=E))) hp)

#print axioms phase_jet
end Model
end Helmholtz.Instability.P1Flow

