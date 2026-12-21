import CnContrastNorm

/-!
Use the exact negative half-order norm. Do not replace it by an L² loss.
The compactly supported multiplier may have more than half a derivative,
so its Fourier weight suffices by monotonicity.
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


variable {n m : Medium} {f : Field}

theorem weight_compare (s t : ℝ) (hs : s ≤ t) (u : Field) (ξ : Plane) :
    powerEnergy s u ξ ≤ powerEnergy t u ξ :=
  mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _)) hs)
    (sq_nonneg _)

theorem half_cancellation (u v : Field) (ξ : Plane) :
    ‖hat u ξ*conj (hat v ξ)‖^2 ≤ powerEnergy 2 u ξ*powerEnergy (-1/2) v ξ := by
  have he : ‖hat u ξ*conj (hat v ξ)‖^2 =
      powerEnergy (1/2) u ξ*powerEnergy (-1/2) v ξ := by
    have hh : (1+‖ξ‖^2)^((1/2):ℝ)*(1+‖ξ‖^2)^((-1/2):ℝ) = 1 := by
      rw [← Real.rpow_add (by positivity),show (1/2:ℝ)+(-1/2) = 0 by ring,
        Real.rpow_zero]
    rw [norm_mul,Complex.norm_conj,mul_pow,powerEnergy,powerEnergy,mul_mul_mul_comm,hh,one_mul]
  exact he.trans_le (mul_le_mul_of_nonneg_right
    (weight_compare (1/2) 2 (by norm_num) _ _) (power_nn _ _ _))

theorem dual_bound (hp : PlanePlancherel) (hn : OriginalMedium n) (hm : OriginalMedium m)
    (hf : Continuous f) (hs : HasCompactSupport f)
    {X : ℝ} (hX : 0 ≤ X) (he : Sobolev 2 f X) :
    ‖∫ x, f x*contrast n m x‖ ≤ X*negative n m := by
  have hy := (negative_energy hp hn hm).1
  obtain ⟨hi,hpair⟩ := hp f (contrast n m) hf hs (contrast_cont hn hm)
    (contrast_unit hn hm).compact
  simp only [contrast_real] at hpair
  rw [hpair]
  exact quadratic_pair he.1 hy.1 hi (power_nn _ _) (power_nn _ _)
    (half_cancellation _ _) hX (negative_nn _ _) he.2 hy.2

theorem uniform_negative (hp : PlanePlancherel) {B : ℝ} (hB : 0 ≤ B)
    (hn : OriginalMedium n) (hm : OriginalMedium m)
    (h₁ : ∀ x, |n x-1| ≤ B) (h₂ : ∀ x, |m x-1| ≤ B) :
    negative n m ≤ 2*B*volumeFactor 1 := by
  apply (negative_energy hp hn hm).2.trans
  apply disk_sup (contrast_cont hn hm) (by positivity)
  intro x _
  rw [contrast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have h₀ := abs_le.mp (h₁ x)
  have h₃ := abs_le.mp (h₂ x)
  exact abs_le.mpr ⟨by linarith [h₀.1,h₃.2],by linarith [h₀.2,h₃.1]⟩

#print axioms weight_compare
#print axioms half_cancellation
#print axioms dual_bound
#print axioms uniform_negative

end Helmholtz.Direct.Comparison
end
