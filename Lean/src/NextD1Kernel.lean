import NextD1Smooth

/-! An explicit smooth probability on the unit disk. Its support lies
strictly inside that disk, as required by the signed stencil. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc
open MeasureTheory Filter Set Metric
open scoped Topology ContDiff ENNReal
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (BaseKernel)

def stencilSeed : ContDiffBump (0:Plane) := ⟨1/4,1/2,by norm_num,by norm_num⟩
def stencilDensity : Plane → ℝ := stencilSeed.normed volume
def stencilLaw : Measure Plane := volume.withDensity (fun y => ENNReal.ofReal (stencilDensity y))

theorem base_pos (y : Plane) : 0 ≤ stencilDensity y := stencilSeed.nonneg_normed _

theorem base_smooth : ContDiff ℝ ∞ stencilDensity := by
  unfold stencilDensity ContDiffBump.normed
  exact stencilSeed.contDiff.div_const _

theorem base_closed : tsupport stencilDensity ⊆ closedBall (0:Plane) (1/2) := by
  apply closure_minimal _ isClosed_closedBall
  exact (stencilSeed.support_normed_eq (μ:=volume)).subset.trans ball_subset_closedBall

instance law_probability : IsProbabilityMeasure stencilLaw := by
  constructor
  unfold stencilLaw
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (show Integrable stencilDensity volume from stencilSeed.integrable_normed)
      (Eventually.of_forall base_pos)]
  simp [stencilDensity,stencilSeed.integral_normed]

theorem law_unit : ∀ᵐ y ∂stencilLaw, ‖y‖ ≤ 1 := by
  apply ae_iff.mpr
  have hm : MeasurableSet {y : Plane | ¬ ‖y‖ ≤ 1} :=
    (measurableSet_le continuous_norm.measurable measurable_const).compl
  rw [stencilLaw,withDensity_apply _ hm]
  have he : (fun y => ENNReal.ofReal (stencilDensity y)) =ᵐ[volume.restrict {y : Plane | ¬ ‖y‖ ≤ 1}]
      (fun _ => 0) := by
    filter_upwards [ae_restrict_mem hm] with y hy
    have hz : stencilDensity y = 0 := by
      by_contra hn
      have ht := base_closed (subset_tsupport stencilDensity hn)
      rw [mem_closedBall,dist_zero_right] at ht
      exact hy (by linarith)
    simp [hz]
  rw [lintegral_congr_ae he]
  simp

theorem seed_kernel : BaseKernel stencilLaw stencilDensity := by
  refine ⟨⟨base_smooth,?_⟩,base_pos,?_,law_unit,?_⟩
  · exact (isCompact_closedBall (0:Plane) (1/2)).of_isClosed_subset
      (isClosed_tsupport _) base_closed
  · exact base_closed.trans (closedBall_subset_ball (by norm_num))
  · intro f _
    have ht : ∀ᵐ y ∂(volume : Measure Plane), ENNReal.ofReal (stencilDensity y) < ⊤ :=
      Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
    rw [stencilLaw,integral_withDensity_eq_integral_toReal_smul
      base_smooth.continuous.measurable.ennreal_ofReal ht]
    apply integral_congr_ae
    filter_upwards with y
    rw [ENNReal.toReal_ofReal (base_pos y),smul_eq_mul]
#print axioms seed_kernel
end Helmholtz.Nontrapping.ShellGain.Arc
end
