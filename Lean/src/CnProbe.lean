import CnFrequencyMean
import CnScaleDisk

/-!
Positive-axis continuity for equation (dataHS). Restrict the actual
plane wave to the unit disk. Its Hilbert-space continuity is in both the
frequency and the full real angle parameter, with no selection of phases.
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


def probe (k α : ℝ) : Space := onBall 1 (inc k α) (incident_smooth k α).continuous

theorem probe_ae (k α : ℝ) :
    (fun x ↦ probe k α x) =ᵐ[volume] (ball 1).indicator (inc k α) :=
  ball_ae _ _ _

theorem inc_unit (k α : ℝ) (x : Plane) : ‖inc k α x‖ = 1 := by
  simp [inc,turn,Complex.norm_exp]

theorem probe_difference (p q : ℝ × ℝ) :
    ‖probe p.1 p.2-probe q.1 q.2‖^2 =
      ∫ x, ‖inc p.1 p.2 x-inc q.1 q.2 x‖^2 ∂volDisk 1 := by
  rw [Helmholtz.WaveWindow.FirstWave.PlanarTests.space_mass,volDisk,
    ← integral_indicator (show MeasurableSet (ball 1) from measurableSet_ball)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (probe p.1 p.2) (probe q.1 q.2),
    probe_ae p.1 p.2,probe_ae q.1 q.2] with x hx hy hz
  rw [hx,Pi.sub_apply,hy,hz]
  by_cases h : x ∈ ball 1 <;> simp [h]

theorem probe_continuous : Continuous (fun p : ℝ × ℝ ↦ probe p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  have hp (x : Plane) : Continuous (fun p : ℝ × ℝ ↦ inc p.1 p.2 x) := by
    unfold inc turn projection
    fun_prop
  have hh : Tendsto (fun p : ℝ × ℝ ↦ ∫ x, ‖inc p.1 p.2 x-inc q.1 q.2 x‖^2 ∂volDisk 1)
      (𝓝 q) (𝓝 (∫ _x, (0:ℝ) ∂volDisk 1)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (4:ℝ))
    · filter_upwards with p
      exact (((incident_smooth p.1 p.2).continuous.sub
        (incident_smooth q.1 q.2).continuous).norm.pow 2).aestronglyMeasurable
    · filter_upwards with p
      filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
      rw [inc_unit,inc_unit]
      norm_num
    · exact integrable_const _
    · filter_upwards with x
      have ht : Continuous (fun p : ℝ × ℝ ↦ ‖inc p.1 p.2 x-inc q.1 q.2 x‖^2) :=
        ((hp x).sub continuous_const).norm.pow 2
      simpa using ht.tendsto q
  rw [integral_zero] at hh
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hh.eventually (Iio_mem_nhds (sq_pos_of_pos he))] with p hp'
  rw [dist_eq_norm]
  have hq : ‖probe p.1 p.2-probe q.1 q.2‖^2 < ε^2 := by
    rw [probe_difference]
    exact hp'
  nlinarith [norm_nonneg (probe p.1 p.2-probe q.1 q.2)]

#print axioms probe_ae
#print axioms inc_unit
#print axioms probe_difference
#print axioms probe_continuous

end Helmholtz.Direct.Comparison
end
