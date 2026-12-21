import CnSourceSynthesis

/-!
Equation (cost), lines 564–566 and 651–657. The constants controlling the
exponent depend only on α. K remains a real parameter. The lower frequency
αK₀ will be used separately in bounding the low Hankel orders.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison

open Helmholtz.Optimality.AngularParity.Disk (pointKernel cylindrical signedFactor)
open Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Radial.SignedGraf (band in_band band_step cost sourceMode weighted moments density)


def penalty (K : ℝ) (N : ℕ) := (N:ℝ) * Real.log (Real.exp 1 + (N:ℝ)/K)
def windowRate (α : ℝ) := 5 + Real.log (1+1/(2*α))

variable {K k α : ℝ} {N : ℕ}

theorem penalty_ge (hK : 0 < K) (N : ℕ) : (N:ℝ) ≤ penalty K N := by
  have h := Real.log_le_log (Real.exp_pos 1)
    (le_add_of_nonneg_right (show 0 ≤ (N:ℝ)/K by positivity))
  rw [Real.log_exp] at h
  exact le_mul_of_one_le_right (by positivity) h

theorem penalty_nn (hK : 0 < K) (N : ℕ) : 0 ≤ penalty K N :=
  (Nat.cast_nonneg _).trans (penalty_ge hK N)

theorem windowRate_pos (hα : 0 < α) : 0 < windowRate α := by
  have ht := Real.log_nonneg (le_add_of_nonneg_right (show 0 ≤ 1/(2*α) by positivity))
  unfold windowRate
  linarith

theorem window_major (hα : 0 < α) (hK : 0 < K) (hk : α*K ≤ k) (N : ℕ) :
    1+(N:ℝ)/(2*k) ≤ (1+1/(2*α))*(Real.exp 1 + N/K) := by
  have hk₀ := (mul_pos hα hK).trans_le hk
  have he : (N:ℝ)/(2*k) ≤ 1/(2*α)*((N:ℝ)/K) := by
    rw [show 1/(2*α)*((N:ℝ)/K) = N/(2*(α*K)) by field_simp <;> ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hk (by norm_num))
  have h₁ : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  linarith only [he,h₁,show 0 ≤ (N:ℝ)/K by positivity,
    show 0 ≤ 1/(2*α)*Real.exp 1 by positivity]

theorem window_power (hα : 0 < α) (hK : 0 < K) (hk : α*K ≤ k) (N : ℕ) :
    (1+(N:ℝ)/(2*k))^N ≤ Real.exp ((1+Real.log (1+1/(2*α)))*penalty K N) := by
  have hk₀ := (mul_pos hα hK).trans_le hk
  have h₀ := pow_le_pow_left₀ (by positivity) (window_major hα hK hk N) N
  apply h₀.trans
  let A := 1+1/(2*α)
  let B := Real.exp 1 + (N:ℝ)/K
  have ha : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have hb : 0 < B := by unfold B; positivity
  have ht : (A*B)^N = Real.exp ((N:ℝ)*Real.log (A*B)) := by
    rw [Real.exp_nat_mul,Real.exp_log (mul_pos (zero_lt_one.trans_le ha) hb)]
  change (A*B)^N ≤ Real.exp ((1+Real.log A)*penalty K N)
  rw [ht,Real.log_mul (zero_lt_one.trans_le ha).ne' hb.ne',Real.exp_le_exp]
  have hh := mul_le_mul_of_nonneg_left (penalty_ge hK N) (Real.log_nonneg ha)
  change Real.log A*N ≤ Real.log A*(N*Real.log B) at hh
  change (N:ℝ)*(Real.log A+Real.log B) ≤ (1+Real.log A)*(N*Real.log B)
  linarith only [hh]

theorem root_dim (N : ℕ) : Real.sqrt (2*π * (2*(N:ℝ)+1)) ≤
    Real.sqrt (2*π)*(1+(N:ℝ)) := by
  rw [Real.sqrt_mul (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply (Real.sqrt_le_iff).mpr
  exact ⟨by positivity,by nlinarith [sq_nonneg (N:ℝ)]⟩

#print axioms penalty_ge
#print axioms penalty_nn
#print axioms windowRate_pos
#print axioms window_major
#print axioms window_power
#print axioms root_dim

end Helmholtz.Direct.Comparison
end
