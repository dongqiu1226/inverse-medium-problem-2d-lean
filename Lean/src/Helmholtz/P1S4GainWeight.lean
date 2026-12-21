import Helmholtz.P1S4Gain

/-! Lemma 4.4, C. Off-diagonal decay may be transferred to
the adjacent input point at the expense of one matching row
moment. This is a pointwise estimate before integration. -/
noncomputable section
open Set Filter Topology MeasureTheory
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1ShortJoin Helmholtz.P1S4Short
namespace Helmholtz.P1S4Actual

variable {m : ℝ → Plane → ℝ} {b : Symbol} {K : Term}

theorem Gain.shift (hk : Gain m b K) (hu : bounded K)
    {R ε : ℝ} (hR : 0 < R) (he : 0 < ε) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x y t,
    distance x y (h*tau t) ≤ R → Miss (m h) b ε x y (h*tau t) → ∀ z,
    weight h x y (h*tau t)^N * ‖K h x z t‖ ≤ C*(1+‖h⁻¹ • (z-y)‖)^N := by
  obtain ⟨B,hB,h₁⟩ := hu
  obtain ⟨D,hD,h₂⟩ := hk (2*R) (by positivity) (ε/4) (by positivity) N
  have hf := fraction_pos he
  let C := max (2^N*D) (((fraction ε)⁻¹)^N*B)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin,h₁,h₂] with h hh hb hd x y t hr hs z
  have hp := weight_pos hh x y (h*tau t)
  rcases le_total ‖z-y‖ (fraction ε * distance x y (h*tau t)) with hz|hz
  · obtain ⟨h₃,h₄⟩ := hs.move he hz
    have h₅ : distance x z (h*tau t) ≤ 2*R := by
      have h₆ := hz.trans (mul_le_mul_of_nonneg_right (show fraction ε ≤ 1/2 from min_le_left _ _)
        (distance_nonneg x y (h*tau t)))
      linarith [distance_triangle x y z (h*tau t)]
    have hw := pow_le_pow_left₀ hp.le (moving_weight hh h₄) N
    rw [mul_pow] at hw
    refine (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (hd _ _ _ h₅ h₃) (by positivity : 0 ≤ (2:ℝ)^N)).trans ?_
    exact (show 2^N * D ≤ C from le_max_left _ _).trans (le_mul_of_one_le_right hC.le
      (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))))
  have hw := pow_le_pow_left₀ hp.le (remote_weight hh he hz) N
  rw [mul_pow] at hw
  refine (mul_le_mul hw (hb x z t) (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

#print axioms Gain.shift
end Helmholtz.P1S4Actual
end
