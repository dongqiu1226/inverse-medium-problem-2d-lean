import CnAngularSwap
import InxOperators

/-!
The paper uses the open unit disk for the spatial integral. Continuity of
the original coefficients extends the identity n=1 to the boundary circle.
All volume integrals in this file use the same unnormalized planar measure
as the other scattering arguments.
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


def InUnit (f : Field) := ∀ x, 1 ≤ ‖x‖ → f x = 0

theorem OriginalMedium.edge {n : Medium} (hn : OriginalMedium n) {x : Plane}
    (hx : 1 ≤ ‖x‖) : n x = 1 := by
  rcases hx.eq_or_lt with he|he
  · have h₁ : Tendsto (fun t : ℝ ↦ n (t • x)) (𝓝[>] 1) (𝓝 (n x)) := by
      have hc : Continuous (fun t : ℝ ↦ n (t • x)) :=
        hn.1.continuous.comp (continuous_id.smul continuous_const)
      simpa only [one_smul] using ((hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi (1:ℝ))))
    have hh : (fun t : ℝ ↦ n (t • x)) =ᶠ[𝓝[>] 1] (fun _ ↦ (1:ℝ)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      apply hn.2.2
      have hp : 1 < t := ht
      rw [norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ t),← he,mul_one]
      exact hp
    exact tendsto_nhds_unique (h₁.congr' hh) tendsto_const_nhds
  · exact hn.2.2 _ he

variable {f : Field} {n : Medium}

theorem defect_unit (hn : OriginalMedium n) (k : ℝ) (v : Field) :
    InUnit (defect n k v) := by
  intro x hx
  simp [defect,hn.edge hx]

theorem InUnit.compact (hs : InUnit f) : HasCompactSupport f := by
  apply (isCompact_closedBall (0:Plane) 1).of_isClosed_subset (isClosed_tsupport f)
  exact disk_support (fun y hy ↦ hs _ hy.le)

theorem InUnit.indicator (hs : InUnit f) : ballOne.indicator f = f := by
  funext x
  by_cases h : x ∈ ballOne
  · exact Set.indicator_of_mem h f
  · have hx : 1 ≤ ‖x‖ := le_of_not_gt fun he ↦ h (mem_ball.mpr he)
    rw [Set.indicator_of_notMem h,hs _ hx]

theorem InUnit.integral (hs : InUnit f) :
    (∫ x, f x) = ∫ x, f x ∂unitDisk := by
  rw [unitDisk,← integral_indicator ball_meas,hs.indicator]

theorem InUnit.lift (hs : InUnit f) (hi : Integrable f unitDisk) : Integrable f := by
  have he := (integrable_indicator_iff (μ := volume) ball_meas).mpr (show IntegrableOn f ballOne volume from hi)
  rwa [hs.indicator] at he

theorem InUnit.square (hs : InUnit f) (hf : Continuous f) : MemLp f 2 volume := by
  have hi := Helmholtz.WaveWindow.FirstWave.CommonDisk.local_mem hf 1
  change MemLp (ballOne.indicator f) 2 volume at hi
  rwa [hs.indicator] at hi

theorem cap_unit (hf : Continuous f) : ∃ M : ℝ, ∀ᵐ x ∂unitDisk, ‖f x‖ ≤ M := by
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0:Plane) 1).exists_isMaxOn
    ⟨0,Metric.mem_closedBall_self zero_le_one⟩ hf.norm.continuousOn
  refine ⟨‖f z‖,?_⟩
  filter_upwards [unit_ae] with x hx
  exact hz (show x ∈ Metric.closedBall (0:Plane) 1 by simpa [Metric.mem_closedBall] using hx)

#print axioms OriginalMedium.edge
#print axioms defect_unit
#print axioms InUnit.compact
#print axioms InUnit.indicator
#print axioms InUnit.integral
#print axioms InUnit.lift
#print axioms InUnit.square
#print axioms cap_unit

end Helmholtz.Direct.Comparison
end
