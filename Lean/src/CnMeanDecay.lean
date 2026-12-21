import CnFloorRadius

/-!
Corollary 3.1, lines 741–744. Smallness of the error is derived from the
condition on Q/K. In particular the proof never replaces log(e+1/δ)
by log(1/δ) for unrestricted positive δ.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison

open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae volumeFactor ball_norm)

open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent

open Helmholtz.Optimality.AngularParity.Disk (ballOne ball_meas)
open Helmholtz.Optimality.AngularParity.Disk.Wide (unitDisk unit_ae unit_inverse inverse_product)

open Helmholtz.Concentration (hat)
open Helmholtz.Concentration.Shortening.Rounding.Trace (powerEnergy power_nn Sobolev)

open Helmholtz.Direct.Interpolation
open Helmholtz.Radial.SignedGraf (Recurrence)


variable {K L C γ δ : ℝ} {N : ℕ}

theorem log_penalty (hK : 0 < K) (hL : 0 ≤ L)
    (hN : (N:ℝ) ≤ γ*(Q K L-K)) (hN' : (N:ℝ) ≤ L) :
    penalty K N ≤ γ*L := by
  have h₁ := Real.log_le_log (by positivity : 0 < Real.exp 1 + (N:ℝ)/K)
    (add_le_add le_rfl (div_le_div_of_nonneg_right hN' hK.le))
  have h₂ := log_one_add_exp (div_nonneg hL hK.le)
  unfold penalty
  calc
    _ ≤ N*Real.log (Real.exp 1 + L/K) :=
      mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ ≤ γ*(Q K L-K)*Real.log (Real.exp 1 + L/K) :=
      mul_le_mul_of_nonneg_right hN (zero_le_one.trans h₂)
    _ = _ := by rw [mul_assoc,q_identity hK hL]

theorem log_small_error (hδ : 0 < δ) (hL : 2 ≤ logError δ) :
    δ ≤ 2*Real.exp (-logError δ) := by
  have h₀ : Real.exp (logError δ) = Real.exp 1 + 1/δ :=
    Real.exp_log (by positivity)
  have he : 2*Real.exp 1 ≤ Real.exp (logError δ) := by
    have hh : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    apply (mul_le_mul_of_nonneg_right hh (Real.exp_pos 1).le).trans
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  have ht : Real.exp 1 ≤ 1/δ := by linarith
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),h₀,mul_add,
    mul_one_div,div_self hδ.ne']
  have hh := (le_div_iff₀ hδ).mp ht
  linarith

theorem data_decay (hK : 0 < K) (hC : 0 < C) (hδ : 0 < δ)
    (hL : 2 ≤ logError δ) (hQ : Q K (logError δ) ≤ 2*logError δ)
    (hN : (N:ℝ) ≤ fraction C*(Q K (logError δ)-K)) (hN' : (N:ℝ) ≤ logError δ)
    {Δ q : ℝ} (hd : Δ ≤ δ) (hq : q ≤ 1/4) :
    Real.exp (C*penalty K N)*Δ ≤ 2*Real.exp (-q*Q K (logError δ)) := by
  have hL' : 0 ≤ logError δ := by linarith
  have hu := mul_le_mul_of_nonneg_left (log_penalty hK hL' hN hN') hC.le
  have hv := mul_le_mul_of_nonneg_right (fraction_small hC) hL'
  have hw := mul_le_mul_of_nonneg_right hq (hK.le.trans (q_lower hK hL'))
  apply (mul_le_mul_of_nonneg_left (hd.trans (log_small_error hδ hL))
    (Real.exp_pos _).le).trans
  rw [mul_left_comm,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
  linarith

def smallRate (C c : ℝ) := min (1/4) (c*fraction C/4)

theorem smallRate_pos (hC : 0 < C) {c : ℝ} (hc : 0 < c) : 0 < smallRate C c :=
  lt_min (by norm_num) (by have h := fraction_pos hC; positivity)

theorem tail_decay {c Y W : ℝ} (hc : 0 < c) (hY : 0 ≤ Y) (hw : Y ≤ W)
    (hQ : 0 ≤ Q K L) (hN : fraction C*Q K L/4 ≤ (N:ℝ)) :
    Real.exp (-c*(N:ℝ))*Y ≤ W*Real.exp (-(smallRate C c)*Q K L) := by
  have hh := mul_le_mul_of_nonneg_right
    (show smallRate C c ≤ c*fraction C/4 from min_le_right _ _) hQ
  rw [mul_comm W]
  exact mul_le_mul (Real.exp_le_exp.mpr (by
    linarith [mul_le_mul_of_nonneg_left hN hc.le])) hw hY (Real.exp_pos _).le

#print axioms log_penalty
#print axioms log_small_error
#print axioms data_decay
#print axioms smallRate_pos
#print axioms tail_decay

end Helmholtz.Direct.Comparison
end
