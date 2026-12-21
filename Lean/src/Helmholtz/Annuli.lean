import Mathlib

/-! Dyadic summation in the proof of Theorem 1.1, lines 1384–1408.
All assumptions in these scalar reductions are explicit. -/
namespace Helmholtz2D.Annuli
open Finset

theorem geometric_decay {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (n : ℕ) :
    (∑ j ∈ range n, q^j) ≤ 1 / (1-q) := by
  rw [le_div_iff₀ (sub_pos.mpr h1), geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg h0 n)

theorem geometric_growth {q : ℝ} (h1 : 1 < q) (n : ℕ) :
    (∑ j ∈ range n, q^j) ≤ q^n / (q-1) := by
  rw [le_div_iff₀ (sub_pos.mpr h1), geom_sum_mul]
  exact sub_le_self _ zero_le_one

noncomputable def ratio (a : ℝ) := (2:ℝ) ^ (2 * (a - 1/4))
noncomputable def step (a : ℝ) := max 0 (a - 1 / 4)

theorem below_quarter {a : ℝ} (ha : a < 1/4) (n : ℕ) :
    (∑ j ∈ range n, ratio a ^ j) ≤ 1 / (1 - ratio a) := by
  apply geometric_decay
  · exact Real.rpow_nonneg (by norm_num) _
  · exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

theorem above_quarter {a : ℝ} (ha : 1/4 < a) (n : ℕ) :
    (∑ j ∈ range n, ratio a ^ j) ≤ ratio a ^ n / (ratio a - 1) := by
  apply geometric_growth
  exact Real.one_lt_rpow (by norm_num) (by linarith)

theorem endpoint (n : ℕ) : (∑ j ∈ range n, ratio (1/4) ^ j) = (n : ℝ) := by
  simp [ratio]

theorem iterations :
    step (7/8) = 5/8 ∧ step (5/8) = 3/8 ∧ step (3/8) = 1/8 ∧ step (1/8) = 0 ∧
    (1/4:ℝ) < 7/8 ∧ (1/4:ℝ) < 5/8 ∧ (1/4:ℝ) < 3/8 ∧ (1/8:ℝ) < 1/4 := by
  norm_num [step, max_def]

/-- J is the starting shell and n the number of shells, possibly zero. -/
theorem shells (F : ℕ → ℝ) (J n : ℕ) (B : ℝ) (hb : 0 ≤ B)
    (hF : ∀ i < n, (F (J+i))^2 ≤ B * (1/2:ℝ)^(J+i)) :
    (∑ i ∈ range n, (F (J+i))^2) ≤ 2 * B * (1/2:ℝ)^J := by
  have hh : (∑ j ∈ range n, (1/2:ℝ)^j) ≤ 2 := by
    have h := geometric_decay (q := (1/2:ℝ)) (by norm_num) (by norm_num) n
    norm_num at h
    exact h
  calc
    _ ≤ ∑ i ∈ range n, (B*(1/2:ℝ)^J) * (1/2:ℝ)^i := by
      refine sum_le_sum fun i hi => ?_
      rw [mul_assoc, ← pow_add]
      exact hF i (mem_range.mp hi)
    _ = (B*(1/2:ℝ)^J) * (∑ i ∈ range n, (1/2:ℝ)^i) := by rw [mul_sum]
    _ ≤ (B*(1/2:ℝ)^J) * 2 := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

/-- Combined smallness is used only on Y. A may depend on the fixed large cutoff. -/
theorem absorb {Y A D T u v : ℝ} (hy : 0 ≤ Y) (ha : 0 ≤ A) (hd : 0 ≤ D)
    (hu : 0 ≤ u) (hsmall : u + v ≤ 1/2)
    (h : Y ≤ A*D + u*Y + v*(A*D+Y) + T) :
    Y ≤ 3*A*D + 2*T := by
  have hv : v ≤ 1/2 := by linarith
  have h₁ := mul_le_mul_of_nonneg_right hsmall hy
  have h₂ := mul_le_mul_of_nonneg_right hv (mul_nonneg ha hd)
  linarith only [h,h₁,h₂]

#print axioms geometric_decay
#print axioms geometric_growth
#print axioms below_quarter
#print axioms above_quarter
#print axioms endpoint
#print axioms iterations
#print axioms shells
#print axioms absorb

end Helmholtz2D.Annuli
