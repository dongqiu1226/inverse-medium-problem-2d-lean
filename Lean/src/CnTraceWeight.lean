import CnJet

/-!
Appendix A, lines 2661–2678. One power of vertical decay suffices in the squared estimate. This explicit weight admits an elementary primitive and keeps the logarithm at its endpoint exponent.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff ComplexConjugate
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Trace

def weight (ε η : ℝ) := (1 + |η|)*(1 + ε*|η|)
def price (ε η : ℝ) := 1/weight ε η
def antideriv (ε x : ℝ) := (Real.log (1+x) - Real.log (1+ε*x))/(1-ε)

variable {ε x A : ℝ}

theorem weight_pos (hε : 0 < ε) (x : ℝ) : 0 < weight ε x := by
  unfold weight
  positivity

theorem price_cont (hε : 0 < ε) : Continuous (price ε) :=
  continuous_const.div (by unfold weight; fun_prop) (fun x => (weight_pos hε x).ne')

theorem price_even (ε x : ℝ) : price ε (-x) = price ε x := by
  simp only [price,weight,abs_neg]

theorem antideriv_right (hε : 0 < ε) (he : ε ≤ 1/2) (hx : 0 ≤ x) :
    HasDerivAt (antideriv ε) (price ε x) x := by
  have h₁ := ((hasDerivAt_id' x).const_add 1).log (by positivity)
  have h₂ := (((hasDerivAt_id' x).const_mul ε).const_add 1).log (by positivity)
  have h₃ : 0 < 1-ε := by linarith
  convert (h₁.sub h₂).div_const (1-ε) using 1 <;> try rfl
  all_goals
    simp only [price,weight,abs_of_nonneg hx]
    field_simp
    <;> ring

theorem antideriv_left (hε : 0 < ε) (he : ε ≤ 1/2) (hx : x ≤ 0) :
    HasDerivAt (fun t => -antideriv ε (-t)) (price ε x) x := by
  have hf := (antideriv_right hε he (neg_nonneg.mpr hx)).comp x (hasDerivAt_id' x).neg
  simpa only [Function.comp_def,price_even,mul_neg_one,neg_neg] using! hf.neg

theorem truncated_price (hε : 0 < ε) (he : ε ≤ 1/2) (hA : 0 ≤ A) :
    (∫ x in -A..A, price ε x) = 2*antideriv ε A := by
  have h₁ (x : ℝ) (hx : x ∈ uIcc 0 A) : HasDerivAt (antideriv ε) (price ε x) x :=
    antideriv_right hε he (show x ∈ Icc 0 A by simpa only [uIcc_of_le hA] using hx).1
  have h₂ (x : ℝ) (hx : x ∈ uIcc (-A) 0) :
      HasDerivAt (fun t => -antideriv ε (-t)) (price ε x) x :=
    antideriv_left hε he
      (show x ∈ Icc (-A) 0 by simpa only [uIcc_of_le (neg_nonpos.mpr hA)] using hx).2
  have hi := (price_cont hε).intervalIntegrable (μ := volume)
  have h₀ : antideriv ε 0 = 0 := by simp [antideriv]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-A) 0) (hi 0 A),
    intervalIntegral.integral_eq_sub_of_hasDerivAt h₂ (hi _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt h₁ (hi _ _),neg_zero,neg_neg,h₀]
  ring

theorem price_upper (hε : 0 < ε) (he : ε ≤ 1/2) (hA : 0 ≤ A) :
    (∫ x in -A..A, price ε x) ≤ 4*(-Real.log ε) := by
  have hl : Real.log ε ≤ 0 := Real.log_nonpos hε.le (by linarith)
  have hp := Real.log_le_log (show 0 < ε*(1+A) by positivity)
    (show ε*(1+A) ≤ 1+ε*A by linarith)
  rw [Real.log_mul hε.ne' (by positivity)] at hp
  have hx : antideriv ε A ≤ 2*(-Real.log ε) := by
    unfold antideriv
    rw [div_le_iff₀ (by linarith : 0 < 1-ε)]
    nlinarith only [hp,mul_nonneg (neg_nonneg.mpr hl) (sub_nonneg.mpr he)]
  rw [truncated_price hε he hA]
  linarith

theorem price_square (hε : 0 < ε) (η t v : ℝ) :
    2*t*v ≤ weight ε η*v^2 + t^2 * price ε η := by
  have hw := weight_pos hε η
  rw [price]
  apply le_of_mul_le_mul_left _ hw
  field_simp
  <;> nlinarith only [sq_nonneg (weight ε η*v-t)]

#print axioms weight_pos
#print axioms price_cont
#print axioms price_even
#print axioms antideriv_right
#print axioms antideriv_left
#print axioms truncated_price
#print axioms price_upper
#print axioms price_square

end Helmholtz.Concentration.Shortening.Rounding.Trace
end
