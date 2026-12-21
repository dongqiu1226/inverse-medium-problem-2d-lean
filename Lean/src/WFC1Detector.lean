import WFC1Lift
import WFC1Physical
import WFC1Reciprocity

/-! Section 6.2. Pull the detector back to the same plane as every
reachable source. The detector field occurs linearly, so reversing the
propagation direction has no extra complex conjugation. The opposite
cone is separated from the complementary microlocal pairing. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real
namespace Helmholtz.Instability.P1HS.Cone.WFC1
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Visits

theorem transpose_cut (v : Waves area) (y : GlobalWave) :
    bilinear v (cutDisk y) = inner ℂ (star y) (zeroExtend v) := by
  let g := fun z : ℂ => extendDisk v z * y z
  have hz : ∀ z ∉ Metric.closedBall (0:ℂ) 4, g z = 0 := by
    intro z hh
    rw [Metric.mem_closedBall,dist_zero_right] at hh
    simp [g,extendDisk,hh]
  rw [bilinear,L2.inner_def]
  trans ∫ z, g (coordinates z) ∂area
  · apply integral_congr_ae
    filter_upwards [cut_disk_ae y] with z h
    rw [h]
    simp only [g,extend_at]
  rw [← coord_embed.measurableEmbedding.integral_map g,coord_area,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star y,MemLp.coeFn_toLp (extend_L2 v)] with z hy hv
  change g z = inner ℂ (star y z) (zeroExtend v z)
  rw [hy,show zeroExtend v z = extendDisk v z from hv,RCLike.inner_apply]
  simp [g]

theorem shift_star (L : ℝ) (j : ℕ) (y : GlobalWave) :
    shiftBack L j (star y) = star (shiftBack L j y) := by
  let h := (back_area L).iterate j
  have hs : ⇑(star y : GlobalWave) =ᵐ[Measure.map (back L)^[j] volume] fun z => star (y z) := by
    rw [h.map_eq]; exact Lp.coeFn_star y
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (star y) h,
    ae_of_ae_map h.measurable.aemeasurable hs,Lp.coeFn_star (shiftBack L j y),
    Lp.coeFn_compMeasurePreserving y h] with z h₁ h₂ h₃ h₄
  exact ((h₁.trans h₂).trans (congrArg star h₄).symm).trans h₃.symm

theorem transpose_patch (v : Waves area) (L : ℝ) (j : ℕ) (y : GlobalWave) :
    bilinear v (liftPatch L j y) = inner ℂ (star y) (localSource L j v) := by
  change bilinear v (cutDisk (shiftBack L j y)) = _
  rw [transpose_cut,← (shiftBack L j).inner_map_map (star y) (localSource L j v),
    shift_star,localSource,shift_cancel]

theorem detector_error (v d : Waves area) (L t : ℝ) (i j : ℕ) (y : GlobalWave)
    (c γ : ℂ) (hc : ‖c‖ = 1) (e : GlobalWave)
    (he : ∀ᵐ z ∂(volume : Measure ℂ), y z ≠ 0 →
      (localSource L j d - c • localSource L i d : GlobalWave) z = e z) :
    ‖testing t γ v (liftPatch L j y) - c • testing t γ v (liftPatch L i y)‖ ≤
      ‖(t^2)⁻¹‖ * (‖γ‖ * (‖y‖ * ‖e‖ +
        (‖bilinear (v-d) (liftPatch L j y)‖ + ‖bilinear (v-d) (liftPatch L i y)‖))) := by
  have split (m : ℕ) : bilinear v (liftPatch L m y) =
      inner ℂ (star y) (localSource L m d) + bilinear (v-d) (liftPatch L m y) := by
    rw [← transpose_patch,← pair_add_left,add_comm d,sub_add_cancel]
  have restrict : inner ℂ (star y) (localSource L j d - c • localSource L i d) =
      inner ℂ (star y) e := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he,Lp.coeFn_star y] with z hz hy
    by_cases h : y z = 0
    · simp [hy,h]
    · rw [hz h]
  rw [testing_apply,testing_apply,smul_comm c ((t^2)⁻¹),← smul_sub,norm_smul,
    smul_eq_mul,mul_left_comm c γ,← mul_sub,norm_mul,split j,split i,mul_add,
    add_sub_add_comm,← inner_smul_right,← inner_sub_right,restrict]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hstar : ‖star y‖ = ‖y‖ := by
    rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (Lp.coeFn_star y),eLpNorm_star]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [hstar] using norm_inner_le_norm (𝕜:=ℂ) (star y) e
  · simpa only [norm_mul,hc,one_mul] using
      (norm_sub_le (bilinear (v-d) (liftPatch L j y)) (c * bilinear (v-d) (liftPatch L i y)))

#print axioms transpose_cut
#print axioms shift_star
#print axioms transpose_patch
#print axioms detector_error
end Helmholtz.Instability.P1HS.Cone.WFC1

