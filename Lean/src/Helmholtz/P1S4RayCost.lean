import Helmholtz.P1S4Ray
import Helmholtz.P1S4JetRow

/-! Lemma 4.2, lines 895–898, C. An order j derivative of a row
costs at most h^(-1-j) in L². The extra power is exactly the
square root of the area of the Fourier support in dimension two. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Mean Helmholtz.P1S4Rows
open scoped ContDiff
namespace Helmholtz.P1S4Embed

theorem price_nonneg {D R : ℝ} (hd : 0 < D) (hr : 0 < R) (j : ℕ) : 0 ≤ cost j D R := by
  unfold cost
  positivity

theorem ray_cost {b : Pair → ℂ} {D R h : ℝ} (hb : ContDiff ℝ ∞ b)
    (hd : 0 < D) (hr : 0 < R) (hh : 0 < h) (hone : h ≤ 1) (j : ℕ)
    (hjet : ∀ i ≤ j, ∀ p, ‖iteratedFDeriv ℝ i b p‖ ≤ D) (x : Plane) :
    ‖iteratedFDeriv ℝ j (row hb h (div_pos hr hh)) x‖ ≤
      R*Real.sqrt unitArea * cost j D R * (h^(j+1))⁻¹ := by
  have ha := price_nonneg hd hr j
  have hf := smooth_value hb h
  have hu := P1S4Bundle.bound (K:=Ball (R/h)) hf j x
    (show 0 ≤ cost j D R * (h^j)⁻¹ by positivity) (by
      intro ξ hξ
      rw [Ball,mem_closedBall,dist_zero_right] at hξ
      exact row_budget j hb hjet hd.le hh hone hr x ξ hξ)
  have hc := (P1S4Bundle.finite (K:=Ball (R/h)) hf j).contDiffAt (x:=x)
  exact ((ray (div_pos hr hh)).norm_iteratedFDeriv_comp_left hc (n:=j) le_rfl).trans
    ((mul_le_mul (ray_norm _) hu (norm_nonneg _) (by positivity)).trans_eq (by
      rw [pow_succ,mul_inv_rev]; ring))

def price (N : ℕ) (D R : ℝ) : ℝ :=
  1 + ∑ j ∈ Finset.range (N+1), R*Real.sqrt unitArea * cost j D R

theorem price_pos {D R : ℝ} (hd : 0 < D) (hr : 0 < R) (N : ℕ) : 0 < price N D R := by
  apply add_pos_of_pos_of_nonneg zero_lt_one
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity) (price_nonneg hd hr i))

theorem ray_cost_bound {b : Pair → ℂ} {D R h : ℝ} (hb : ContDiff ℝ ∞ b)
    (hd : 0 < D) (hr : 0 < R) (hh : 0 < h) (hone : h ≤ 1) (N : ℕ)
    (hjet : ∀ i ≤ N, ∀ p, ‖iteratedFDeriv ℝ i b p‖ ≤ D) (j : ℕ) (hj : j ≤ N) (x : Plane) :
    ‖iteratedFDeriv ℝ j (row hb h (div_pos hr hh)) x‖ ≤
      price N D R * (h^(j+1))⁻¹ := by
  refine (ray_cost hb hd hr hh hone j (fun i hi => hjet i (hi.trans hj)) x).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  · refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    exact Finset.single_le_sum (f:=fun i => R*Real.sqrt unitArea * cost i D R)
      (fun i _ => mul_nonneg (by positivity) (price_nonneg hd hr i))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

#print axioms price_nonneg
#print axioms ray_cost
#print axioms price_pos
#print axioms ray_cost_bound
end Helmholtz.P1S4Embed
end
