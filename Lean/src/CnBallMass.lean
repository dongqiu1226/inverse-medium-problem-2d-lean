import CnFrequencyMean

/-!
Lines 664–675. Both the Fourier ball and negative half norm use angular
frequency ξ, so the transform is (2π)⁻¹ times the integral with phase
−⟪x,ξ⟫. Frequencies in cycles must be multiplied by 2π before this weight
is evaluated. The two measurement angles retain arclength measure.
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


def X (n m : Medium) (r R : ℝ) :=
  Real.sqrt (∫ ξ in Metric.closedBall (0:Plane) R, powerEnergy r (contrast n m) ξ)

theorem X_nonneg (n m : Medium) (r R : ℝ) : 0 ≤ X n m r R := Real.sqrt_nonneg _

theorem contrast_integrable {n m : Medium} (hn : OriginalMedium n)
    (hm : OriginalMedium m) : Integrable (contrast n m) :=
  (contrast_cont hn hm).integrable_of_hasCompactSupport (contrast_unit hn hm).compact

theorem power_cont {n m : Medium} (hn : OriginalMedium n) (hm : OriginalMedium m)
    (r : ℝ) : Continuous (powerEnergy r (contrast n m)) := by
  have hc := hat_continuous_l1 (contrast_integrable hn hm)
  exact ((show Continuous (fun ξ : Plane => 1+‖ξ‖^2) by fun_prop).rpow_const (p := r)
    (fun ξ ↦ Or.inl (by positivity))).mul (hc.norm.pow 2)

theorem X_square (n m : Medium)
    (r R : ℝ) :
    X n m r R ^ 2 =
      ∫ ξ in Metric.closedBall (0:Plane) R, powerEnergy r (contrast n m) ξ := by
  unfold X
  exact Real.sq_sqrt (integral_nonneg (fun ξ ↦ by unfold powerEnergy; positivity))

theorem X_mono {n m : Medium} (hn : OriginalMedium n) (hm : OriginalMedium m)
    {r s R S : ℝ} (hrs : r ≤ s) (hRS : R ≤ S) : X n m r R ≤ X n m s S := by
  let c := Metric.closedBall (0:Plane) R
  let d := Metric.closedBall (0:Plane) S
  have hi : IntegrableOn (powerEnergy s (contrast n m)) d volume := (power_cont hn hm s).continuousOn.integrableOn_compact
    (isCompact_closedBall (0:Plane) S)
  have hh : c ⊆ d := Metric.closedBall_subset_closedBall hRS
  apply Real.sqrt_le_sqrt
  apply (integral_mono_of_nonneg
    (μ := volume.restrict c)
    (Eventually.of_forall (fun ξ ↦ power_nn r (contrast n m) ξ))
    (hi.mono_set hh) (Eventually.of_forall (weight_compare r s hrs _))).trans
  exact setIntegral_mono_set hi (Eventually.of_forall (fun ξ ↦ power_nn s (contrast n m) ξ))
    (Eventually.of_forall (fun _ h ↦ hh h))

#print axioms X_nonneg
#print axioms contrast_integrable
#print axioms power_cont
#print axioms X_square
#print axioms X_mono

end Helmholtz.Direct.Comparison
end
