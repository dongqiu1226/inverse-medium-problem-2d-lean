import CnWindowPower

/-!
Lemma 3.2, lines 650–658. Absorb the three powers from the commutator
source in the exponential density bound, retaining the real interval
[αK,K] and a single density at each k independent of the target point.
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


variable {H : Profile} {S : Field} {α k K A B Y : ℝ} {N : ℕ}

theorem poly4 (hK : 0 < K) (hk : 0 < k) (hk' : k ≤ K) (hN : 16*K ≤ (N:ℝ)) :
    (1+(N:ℝ))*(1+k)^3 ≤ Real.exp (4*penalty K N) := by
  have hn := penalty_ge hK N
  have he : 1+(N:ℝ) ≤ Real.exp (penalty K N) :=
    (by linarith : 1+(N:ℝ) ≤ penalty K N+1).trans (Real.add_one_le_exp _)
  have hi : 1+k ≤ Real.exp (penalty K N) := by linarith
  have hp : Real.exp (4*penalty K N) = Real.exp (penalty K N)^4 := by
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.exp_nat_mul]
  rw [hp,pow_succ' _ 3]
  exact mul_le_mul he (pow_le_pow_left₀ (by positivity) hi _) (by positivity) (by positivity)

theorem cost_major (hα : 0 < α) (hK : 0 < K) (hk : α*K ≤ k) (hk' : k ≤ K)
    (hN : 16*K ≤ (N:ℝ)) (hA : 0 < A) :
    Real.sqrt (2*π*(2*(N:ℝ)+1))*cost A k N*(1+k)^3 ≤
      Real.sqrt (2*π)*A*Real.exp (windowRate α*penalty K N) := by
  have hk₀ := (mul_pos hα hK).trans_le hk
  have h₁ := mul_le_mul (root_dim N)
    (mul_le_mul_of_nonneg_left (window_power hα hK hk N) hA.le)
    (by positivity) (by positivity)
  apply (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (1+k)^3)).trans
  have hp := poly4 hK hk₀ hk' hN
  have he := mul_le_mul_of_nonneg_left hp (show 0 ≤ Real.sqrt (2*π)*A*
    Real.exp ((1+Real.log (1+1/(2*α)))*penalty K N) by positivity)
  have hh : windowRate α*penalty K N =
      (1+Real.log (1+1/(2*α)))*penalty K N + 4*penalty K N := by
    unfold windowRate
    ring
  rw [hh,Real.exp_add]
  linarith only [he]

theorem window_cost (hα : 0 < α) (hK : 0 < K) (hk : α*K ≤ k) (hk' : k ≤ K)
    (hN : 16*K ≤ (N:ℝ)) (d : Relations H) (hA : 0 < A) (hi : Integrable S)
    (hb : ∀ y n, ‖H n (k*radius y)‖ ≤ cost A k n)
    (hB : 0 ≤ B) (hY : 0 ≤ Y) (hs : (∫ y, ‖S y‖) ≤ B*(1+k)^3*Y) :
    ‖trial H k S N‖ ≤ Real.sqrt (2*π)*A*B*Real.exp (windowRate α*penalty K N)*Y := by
  have hk₀ := (mul_pos hα hK).trans_le hk
  have hc : 0 ≤ cost A k N := by unfold cost; positivity
  apply (trial_cost d hA hk₀ hi hb N).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hc) (Real.sqrt_nonneg _)).trans
  linarith only [mul_le_mul_of_nonneg_right (cost_major hα hK hk hk' hN hA)
    (show 0 ≤ B*Y by positivity)]

#print axioms poly4
#print axioms cost_major
#print axioms window_cost

end Helmholtz.Direct.Comparison
end
