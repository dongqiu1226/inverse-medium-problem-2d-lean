import CnVanishing

/-!
Proposition 3.3. The bound is expressed with a factor qⁿ on the left.
Take q=1 at the origin and q=K/(N−K) on the circle. The same exponential
cost then bounds the interpolation polynomial in both steps.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
namespace Helmholtz.Direct.Interpolation


def baseCost (α : ℝ) := 24/(1-α)*Real.exp 1

variable {α K : ℝ} {N j : ℕ}

theorem baseCost_pos (hα : α < 1) : 0 < baseCost α :=
  mul_pos (div_pos (by norm_num) (sub_pos.mpr hα)) (Real.exp_pos _)

theorem width_factor (hα : α < 1) (hK : 0 < K) (hN : 1 ≤ N) :
    3*K ≤ (12/(1-α))*width α K N*(N:ℝ) := by
  have h₀ := width_pos hα hK N
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have he := mul_le_mul_of_nonneg_right hn h₀.le
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hα)]
  linarith only [he,width_eq hα hK N]

theorem power_factorial (N : ℕ) :
    (N:ℝ)^N ≤ Real.exp 1^N * (N.factorial:ℝ) := by
  have he := Real.pow_div_factorial_le_exp (N:ℝ) (by positivity) N
  have hh : Real.exp (N:ℝ) = Real.exp 1^N := by
    simpa only [mul_one] using Real.exp_nat_mul 1 N
  rw [hh,div_le_iff₀ (by positivity)] at he
  exact he

theorem factorial_ratio (hα : α < 1) (hK : 0 < K) (hN : 1 ≤ N) (hj : j ≤ N) :
    (3*K)^N ≤ baseCost α^N *
      (width α K N^N*(j.factorial:ℝ)*((N-j).factorial:ℝ)) := by
  have hp := width_pos hα hK N
  have ha := sub_pos.mpr hα
  apply (pow_le_pow_left₀ (by positivity) (width_factor hα hK hN) N).trans
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left (power_factorial N) (by positivity)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (split_factorial hj) (pow_nonneg (Real.exp_pos 1).le N))
    (by positivity)).trans_eq
  rw [show baseCost α = 12/(1-α)*Real.exp 1*2 by unfold baseCost; ring]
  simp only [mul_pow]
  ring

open Finset

def numerator (X : ℕ → ℝ) (N j : ℕ) (z : ℂ) :=
  ∏ i ∈ others N j, (z-(X i:ℂ))

def cardinal (X : ℕ → ℝ) (N j : ℕ) (z : ℂ) :=
  numerator X N j z / numerator X N j (X j:ℂ)

variable {X : ℕ → ℝ}

theorem denominator (hα : α < 1) (hK : 0 < K) (hj : j ≤ N)
    (hs : ∀ i ≤ N, ∀ l ≤ N, i ≠ l → width α K N*(apart i l:ℝ) ≤ |X i-X l|) :
    width α K N^N*(j.factorial:ℝ)*((N-j).factorial:ℝ) ≤
      ‖numerator X N j (X j)‖ := by
  rw [numerator,norm_prod]
  simp only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact product_lower (width_pos hα hK N).le hj hs

theorem scaled_numerator (hK : 0 < K) (hj : j ≤ N) {q : ℝ} (hq : 0 ≤ q) {z : ℂ}
    (hz : ∀ i ≤ N, q*‖z-(X i:ℂ)‖ ≤ 3*K) :
    q^N * ‖numerator X N j z‖ ≤ (3*K)^N := by
  have he : (∏ i ∈ others N j, q*‖z-(X i:ℂ)‖) ≤
      ∏ _ ∈ others N j, 3*K :=
    prod_le_prod (fun _ _ ↦ by positivity) (fun i hi ↦ hz i (member.mp hi).2)
  rw [prod_mul_distrib,prod_const,prod_const,count_others hj] at he
  rw [numerator,norm_prod]
  exact he

theorem cardinal_bound (hα : α < 1) (hK : 0 < K) (hN : 1 ≤ N) (hj : j ≤ N)
    (hs : ∀ i ≤ N, ∀ l ≤ N, i ≠ l → width α K N*(apart i l:ℝ) ≤ |X i-X l|)
    {q : ℝ} (hq : 0 ≤ q) {z : ℂ} (hz : ∀ i ≤ N, q*‖z-(X i:ℂ)‖ ≤ 3*K) :
    q^N * ‖cardinal X N j z‖ ≤ baseCost α^N := by
  have hd := denominator hα hK hj hs
  have hw := width_pos hα hK N
  have hp : 0 < ‖numerator X N j (X j)‖ := lt_of_lt_of_le (by positivity) hd
  rw [cardinal,norm_div,← mul_div_assoc,div_le_iff₀ hp]
  exact (scaled_numerator hK hj hq hz).trans ((factorial_ratio hα hK hN hj).trans
    (mul_le_mul_of_nonneg_left hd (pow_nonneg (baseCost_pos hα).le N)))

#print axioms baseCost_pos
#print axioms width_factor
#print axioms power_factorial
#print axioms factorial_ratio
#print axioms denominator
#print axioms scaled_numerator
#print axioms cardinal_bound

end Helmholtz.Direct.Interpolation
end
