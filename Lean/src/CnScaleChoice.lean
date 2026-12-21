import CnStableInterpolation
import CnAbsorbWindow

/-!
Proposition 3.3, lines 718–724. The integer multiplier A is fixed before
the frequencies or the interpolation order are chosen. This avoids an
additional rounding error in M=AN without restricting N to a subsequence.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
namespace Helmholtz.Direct.Interpolation


open Helmholtz.Direct.Comparison (penalty penalty_ge penalty_nn)

def nodeRate (α : ℝ) := 4+baseCost α
def graphThreshold (C : ℝ) := 16+Real.exp (C+1)
def expandRate (a : ℕ) := (a:ℝ)*(1+Real.log a)

variable {α K C c : ℝ} {N t : ℕ}

theorem nodeRate_pos (hα : α < 1) : 0 < nodeRate α := by
  unfold nodeRate
  linarith [baseCost_pos hα]

theorem threshold_ge (C : ℝ) : 16 ≤ graphThreshold C :=
  le_add_of_nonneg_right (Real.exp_pos _).le

theorem threshold_radius (hK : 0 < K) (hN : graphThreshold C*K ≤ (N:ℝ)) :
    16*K ≤ (N:ℝ) := (mul_le_mul_of_nonneg_right (threshold_ge _) hK.le).trans hN

theorem factor_power (hK : 0 < K) (hN : graphThreshold C*K ≤ (N:ℝ)) :
    Real.exp (C*(N:ℝ)) * (K/((N:ℝ)-K))^(N+1) ≤ Real.exp (-(N:ℝ)) := by
  have hr : 2*K ≤ (N:ℝ) := by linarith [threshold_radius hK hN]
  have h₀ := tiny_factor hK hr
  have he : K/((N:ℝ)-K) ≤ Real.exp (-(C+1)) := by
    rw [Real.exp_neg,← one_div,div_le_div_iff₀ (by linarith) (by positivity)]
    unfold graphThreshold at hN
    linarith
  apply (mul_le_mul_of_nonneg_left
    ((pow_le_pow_of_le_one h₀.1.le h₀.2 (Nat.le_succ N)).trans
      (pow_le_pow_left₀ h₀.1.le he N)) (Real.exp_pos _).le).trans_eq
  rw [← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  ring

theorem node_budget (hα : α < 1) (hN : 1 ≤ N) :
    2*sampleCost α N*(2*((N:ℝ)+1)) ≤ Real.exp (nodeRate α*(N:ℝ)) := by
  have hb := baseCost_pos hα
  have he := Real.add_one_le_exp (N:ℝ)
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hh : (2:ℝ) ≤ Real.exp N := by linarith
  have ha : baseCost α ≤ Real.exp (baseCost α) := by
    linarith [Real.add_one_le_exp (baseCost α)]
  have hf : 2*((N:ℝ)+1) ≤ Real.exp N*Real.exp N :=
    mul_le_mul hh he (by positivity) (Real.exp_pos _).le
  have hx := mul_le_mul (mul_le_mul hf (pow_le_pow_left₀ hb.le ha N)
    (pow_nonneg hb.le _) (by positivity)) hf (by positivity) (by positivity)
  rw [← Real.exp_nat_mul] at hx
  have heq : nodeRate α*(N:ℝ) = ((N:ℝ)+N+(N:ℝ)*baseCost α)+(N+N:ℝ) := by
    unfold nodeRate
    ring
  simp only [heq,Real.exp_add]
  unfold sampleCost
  linarith only [hx]

theorem expandRate_pos (ht : 1 ≤ t) : 0 < expandRate t := by
  have hn : (1:ℝ) ≤ t := by exact_mod_cast ht
  unfold expandRate
  have he := Real.log_nonneg hn
  positivity

theorem penalty_expand (hK : 0 < K) (ht : 1 ≤ t) (N : ℕ) :
    penalty K (t*N) ≤ expandRate t*penalty K N := by
  have hh : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hp : 0 < (t:ℝ) := zero_lt_one.trans_le hh
  have hb : Real.exp 1 + (t:ℝ)*N/K ≤ t*(Real.exp 1+(N:ℝ)/K) := by
    rw [mul_add,← mul_div_assoc]
    exact add_le_add (le_mul_of_one_le_left (Real.exp_pos _).le hh) le_rfl
  have he := Real.log_le_log (by positivity) hb
  rw [Real.log_mul hp.ne' (by positivity)] at he
  have hi := mul_le_mul_of_nonneg_left (penalty_ge hK N) (Real.log_nonneg hh)
  unfold expandRate penalty at *
  push_cast
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ (t:ℝ)*N by positivity),
    mul_le_mul_of_nonneg_left hi hp.le]

theorem choose_cutoff (hα : α < 1) (hc : 0 < c) :
    ∃ t : ℕ, 1 ≤ t ∧ nodeRate α+1 ≤ c*(t:ℝ) := by
  obtain ⟨t,ht⟩ := exists_nat_gt ((nodeRate α+1)/c)
  have hp := nodeRate_pos hα
  have hn : 0 < (t:ℝ) := lt_trans (by positivity) ht
  exact ⟨t,show 0 < t by exact_mod_cast hn,by linarith [(div_lt_iff₀ hc).mp ht]⟩

#print axioms nodeRate_pos
#print axioms threshold_ge
#print axioms threshold_radius
#print axioms factor_power
#print axioms node_budget
#print axioms expandRate_pos
#print axioms penalty_expand
#print axioms choose_cutoff

end Helmholtz.Direct.Interpolation
end
