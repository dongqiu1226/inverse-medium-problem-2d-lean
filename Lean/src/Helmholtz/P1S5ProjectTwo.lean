import Helmholtz.P1S5AngularGraph

/-!
Class C. Lemma 5.9, source/main.tex 3082–3112.
Interpolate two angular derivatives against the uniform error
before projecting. A spatial Taylor remainder of size t² hence
gives a projected remainder of size t^(3/2), without differentiating
the remainder in both the spatial and angular variables.
-/
noncomputable section
namespace Helmholtz.P1S5Angular
open MeasureTheory AddCircle Finset Real
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1300000

variable {f g u : Wave} {B t : ℝ}

theorem weighted_two (hf : Graph f g) (hg : Graph g u) (t : ℝ) (σ : Bool) (N : ℕ) :
    (∑ n ∈ Finset.range N, W t n * ‖coeff (asReal f) (mode σ n)‖^2) ≤
      2 * energy (asReal f) + t^4 * energy (asReal u) := by
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (parseval_sign (asReal_continuous f) σ N) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (parseval_sign (asReal_continuous u) σ N) (by positivity : 0 ≤ t^4)))
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro n _
  rw [coeff_deriv (asReal_period g) hg (asReal_continuous u),
    coeff_deriv (asReal_period f) hf (asReal_continuous g),W]
  let x := t*((n:ℝ)+1)
  have he : 1+x^2 ≤ 2+x^4 := by nlinarith [sq_nonneg (x^2-1)]
  refine (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans_eq ?_
  unfold x
  ring

theorem two_partial (hf : Graph f g) (hg : Graph g u) (ht : 0 < t) (σ : Bool) (N : ℕ) :
    (∑ n ∈ Finset.range N, ‖coeff (asReal f) (mode σ n)‖) ≤
      √((2/t) * (2*energy (asReal f) + t^4*energy (asReal u))) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hn (n : ℕ) : 0 ≤ W t n * ‖coeff (asReal f) (mode σ n)‖^2 :=
    mul_nonneg (weight_pos _ _).le (sq_nonneg _)
  refine le_trans (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range N)
    (fun n _ => (inv_pos.mpr (weight_pos t n)).le) (fun n _ => hn n) ?_)
    (mul_le_mul (inverse_sum ht N) (weighted_two hf hg t σ N)
      (sum_nonneg fun n _ => hn n) (by positivity))
  intro n _
  rw [inv_mul_cancel_left₀ (weight_pos t n).ne']

theorem Graph.bound_two (hf : Graph f g) (hg : Graph g u) (ht : 0 < t)
    (h₀ : ‖f‖ ≤ B*t^2) (h₂ : ‖u‖ ≤ B) (σ : Bool) :
    ‖project σ f‖ ≤ 3*B*√t*t := by
  have hb : 0 ≤ B := (norm_nonneg _).trans h₂
  refine (proj_norm (hf.sum σ)).trans ?_
  rw [← unroll f]
  refine (Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _)
    (two_partial hf hg ht σ)).trans ?_
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have he := energy_bound (asReal_continuous f) (fun x => (f.norm_coe_le_norm _).trans h₀)
  have hu := energy_bound (asReal_continuous u) (fun x => (u.norm_coe_le_norm _).trans h₂)
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ) ≤ 2)) (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ t^4)))
    (by positivity : 0 ≤ 2/t)).trans ?_
  rw [mul_pow (_*√t),mul_pow (3*B),Real.sq_sqrt ht.le]
  rw [div_mul_eq_mul_div,div_le_iff₀ ht]
  nlinarith only [show 0 ≤ B^2*t^4 by positivity]

#print axioms weighted_two
#print axioms two_partial
#print axioms Graph.bound_two
end Helmholtz.P1S5Angular
end
