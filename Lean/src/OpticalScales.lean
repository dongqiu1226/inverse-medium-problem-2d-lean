import CircularMedium

/-!
Lemma 5.4. Explicit simultaneous selection of the radii in the single
frequency argument. Powers are kept integral so that a zero error is
handled without dividing by the error. All statements are pointwise in
the continuous frequency, with no exceptional sequence.
-/
noncomputable section
namespace Helmholtz.Simple.OpticalEstimate
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

theorem root_positive {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < n) :
    ∃ r : ℝ, 0 < r ∧ r^n = x := by
  refine ⟨x^((n:ℝ)⁻¹),Real.rpow_pos_of_pos hx _,?_⟩
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_natCast,← Real.rpow_mul hx.le,inv_mul_cancel₀ hn',Real.rpow_one]

def radiusCost (L M k : ℝ) := 64 * |k| * M + (5/L)^5

theorem select_radius {L M k ε : ℝ} (hL : 0 < L) (hm : 0 ≤ M)
    (he : (76880*ε)^5 * (radiusCost L M k)^2 < 1) :
    ∃ r : ℝ, 0 < r ∧ 5*r ≤ L ∧ |k| * M*(2*r)^5 ≤ 1/2 ∧ 76880*ε < r^2 := by
  let W := radiusCost L M k
  have hw : 0 < W := by unfold W radiusCost; positivity
  obtain ⟨r,hr,heq⟩ := root_positive (inv_pos.mpr hw) (by decide : 0 < (5:ℕ))
  have hmul : W*r^5 = 1 := by rw [heq,mul_inv_cancel₀ hw.ne']
  have hlo : (5/L)^5 ≤ W := le_add_of_nonneg_left (by positivity)
  have hhi : 64*|k| * M ≤ W := le_add_of_nonneg_right (by positivity)
  refine ⟨r,hr,?_,?_,?_⟩
  · have h : (5/L*r)^5 ≤ 1 := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right hlo (by positivity : 0 ≤ r^5)).trans hmul.le
    have hh : 5/L*r ≤ 1 := by
      by_contra! hh
      exact (one_lt_pow₀ hh (by decide : (5:ℕ) ≠ 0)).not_ge h
    rw [div_mul_eq_mul_div,div_le_iff₀ hL,one_mul] at hh
    exact hh
  · have ht := (mul_le_mul_of_nonneg_right hhi (by positivity : 0 ≤ r^5)).trans hmul.le
    linarith only [ht]
  · by_contra! hh
    have hh' := pow_le_pow_left₀ (sq_nonneg r) hh 5
    have hh'' := mul_le_mul_of_nonneg_right hh' (sq_nonneg W)
    have hc : (r^2)^5 * W^2 = 1 := by
      calc
        _ = (W*r^5)^2 := by ring
        _ = _ := by rw [hmul,one_pow]
    exact he.not_ge (hc.ge.trans hh'')

/-- Positive budgets allow exact balancing. For a nonpositive budget
any positive step suffices, and a second choice by contradiction forces
zero output. No lower bound on the measurement error is introduced. -/
theorem optimize_step {A B Y ε : ℝ} (ha : 0 < A) (hb : 0 < B) (hy : 0 ≤ Y)
    (h : ∀ s : ℝ, 0 < s → ε ≤ B*(A*s^10) → Y ≤ 97*A*s^8) :
    B^4 * Y^5 ≤ 97^5 * A * ε^4 := by
  by_cases he : 0 < ε
  · obtain ⟨s,hs,hs'⟩ := root_positive (div_pos he (mul_pos hb ha)) (by decide : 0 < (10:ℕ))
    have hE : ε = B*(A*s^10) := by rw [hs',← mul_assoc,mul_div_cancel₀ _ (by positivity)]
    have hh := h s hs hE.le
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hh 5)
      (by positivity : 0 ≤ B^4)).trans_eq ?_
    rw [hE]
    ring
  · have hz : Y = 0 := by
      by_contra hn
      have hy' := lt_of_le_of_ne hy (Ne.symm hn)
      obtain ⟨s,hs,hs'⟩ := root_positive (div_pos hy' (show 0 < 194*A by positivity))
        (by decide : 0 < (8:ℕ))
      have h₁ := h s hs ((le_of_not_gt he).trans (by positivity))
      have h₂ : 194*A*s^8 = Y := by rw [hs',mul_div_cancel₀ _ (by positivity)]
      linarith
    rw [hz,zero_pow (by decide : (5:ℕ) ≠ 0),mul_zero]
    positivity

/-- A zero fourth-derivative seminorm is covered by the same statement,
using an upper bound M+1 for both scale choices. -/
theorem optimized {L M k Y ε : ℝ} (hl : 0 < L) (hm : 0 ≤ M) (hk : 0 < k) (hy : 0 ≤ Y)
    (he : (76880*ε)^5 * radiusCost L (M+1) k ^ 2 < 1)
    (h : ∀ r : ℝ, 0 < r → 5*r ≤ L → |k| * (M+1)*(2*r)^5 ≤ 1/2 → 76880*ε < r^2 →
      ∀ s : ℝ, 0 < s → ε ≤ (2*k/π)^2 * (L^2*(M+1)^2*s^10) →
        Y ≤ 97 * L^2*(M+1)^2*s^8) :
    (2*k/π)^8 * Y^5 ≤ 97^5 * L^2 * (M+1)^2 * ε^4 := by
  obtain ⟨r,hr,hL,hM,hs⟩ := select_radius hl (show 0 ≤ M+1 by positivity) he
  have h₁ := optimize_step (A := L^2*(M+1)^2) (B := (2*k/π)^2)
    (ε := ε) (by positivity) (by positivity) hy (fun s ht hb => by
      simpa only [mul_assoc] using h r hr hL hM hs s ht hb)
  convert h₁ using 1 <;> ring

#print axioms root_positive
#print axioms select_radius
#print axioms optimize_step
#print axioms optimized
end Helmholtz.Simple.OpticalEstimate
end
