import CnGrafTheorem

/-!
Sections 2 and 3. A true angular L² input is integrable on one finite turn.
Local bounds on the total field only use continuity on compact cylinders. In
particular the constants used for Fubini have no role in the final estimate.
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


def averageTurn (f : Slice) (g : CircleL2) :=
  (∫ θ, f θ*g θ ∂ν)/((2*π:ℝ):ℂ)

theorem density_integrable (g : CircleL2) : Integrable (fun θ ↦ g θ) ν := by
  letI := finite_arc
  exact (Lp.memLp g).integrable (by norm_num)

theorem angle_ae : ∀ᵐ θ ∂ν, θ ∈ Icc 0 (2*π) := by
  unfold ν
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  exact Ioc_subset_Icc_self hθ

theorem plane_angle_ae : ∀ᵐ p ∂(volume : Measure Plane).prod ν, p.2 ∈ Icc 0 (2*π) := by
  exact Measure.quasiMeasurePreserving_snd.ae angle_ae

variable {U : TotalField} {f : Slice}

theorem field_cap (hc : Continuous (Function.uncurry U)) {R : ℝ} (hR : 0 ≤ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Plane, ‖x‖ ≤ R → ∀ θ ∈ Icc 0 (2*π), ‖U x θ‖ ≤ M := by
  have hs := (isCompact_closedBall (0:Plane) R).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 2*π))
  obtain ⟨z,_,hz⟩ := hs.exists_isMaxOn
    ⟨(0,0),Metric.mem_closedBall_self hR,le_rfl,by positivity⟩ hc.norm.continuousOn
  refine ⟨_,norm_nonneg (U z.1 z.2),?_⟩
  intro x h θ ht
  exact hz (show (x,θ) ∈ Metric.closedBall (0:Plane) R ×ˢ Icc 0 (2*π) from
    ⟨by simpa [Metric.mem_closedBall] using h,ht⟩)

theorem continuous_times_density (hf : Continuous f) (g : CircleL2) :
    Integrable (fun θ ↦ f θ*g θ) ν := by
  obtain ⟨z,_,hz⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2*π)).exists_isMaxOn
    ⟨0,le_rfl,by positivity⟩ hf.norm.continuousOn
  exact (density_integrable g).bdd_mul hf.aestronglyMeasurable
    (angle_ae.mono fun _ hx ↦ hz hx)

theorem synthesis_cont (hc : Continuous (Function.uncurry U)) (g : CircleL2) :
    Continuous (synthesisValue U g) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨M,hM,hm⟩ := field_cap hc (show 0 ≤ ‖x‖+1 by positivity)
  have hi (y : Plane) := continuous_times_density (f := U y)
    (hc.comp (continuous_const.prodMk continuous_id)) g
  have he : ∀ᶠ y in 𝓝 x, ∀ᵐ θ ∂ν, ‖U y θ*g θ‖ ≤ M*‖g θ‖ := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖x‖ < ‖x‖+1 by linarith)] with y hy
    filter_upwards [angle_ae] with θ hθ
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hm _ hy.le θ hθ) (norm_nonneg _)
  have hθ (θ : ℝ) : Continuous (fun y ↦ U y θ) :=
    hc.comp (continuous_id.prodMk continuous_const)
  have ht : Tendsto (fun y ↦ ∫ θ, U y θ*g θ ∂ν) (𝓝 x) (𝓝 (∫ θ, U x θ*g θ ∂ν)) :=
    tendsto_integral_filter_of_dominated_convergence (fun θ ↦ M*‖g θ‖)
      (Eventually.of_forall fun y ↦ (hi y).aestronglyMeasurable) he
      ((density_integrable g).norm.const_mul _)
      (Eventually.of_forall fun θ ↦ ((hθ θ).tendsto x).mul_const _)
  exact ht.div_const _

#print axioms density_integrable
#print axioms angle_ae
#print axioms plane_angle_ae
#print axioms field_cap
#print axioms continuous_times_density
#print axioms synthesis_cont

end Helmholtz.Direct.Comparison
end
