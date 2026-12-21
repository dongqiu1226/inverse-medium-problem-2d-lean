import WFC1FinishPhysical
import HourFFourier

/-! Covariance of Fourier mass under an arbitrary local Euclidean
isometry. The linear part is constructed from the distance identity.
The new test is compactly supported near the image point. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
variable {τ : ℂ → ℂ} {U : Set ℂ} {u v : Waves area}

theorem rigid_form (h : Isometry τ) :
    ∃ (L : ℂ ≃ₗᵢ[ℝ] ℂ) (b : ℂ), τ = fun z => L z + b := by
  let f := fun x => τ x - τ 0
  have hn (x) : ‖f x‖ = ‖x‖ := by
    change ‖τ x-τ 0‖ = ‖x‖
    rw [← dist_eq_norm,h.dist_eq,dist_zero_right]
  have hi (x y) : inner ℝ (f x) (f y) = inner ℝ x y := by
    have he : ‖f x-f y‖ = ‖x-y‖ := by
      simp only [f,sub_sub_sub_cancel_right,← dist_eq_norm,h.dist_eq]
    have hs := congrArg (fun s : ℝ => s^2) he
    change ‖f x-f y‖^2 = ‖x-y‖^2 at hs
    rw [norm_sub_sq_real,hn,hn,norm_sub_sq_real x y] at hs
    linarith
  have test (x y : ℂ) (hxy : inner ℝ (x-y) (x-y) = 0) : x = y := by
    rw [real_inner_self_eq_norm_sq] at hxy
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hxy))
  let F : ℂ →ₗ[ℝ] ℂ := {
    toFun := f
    map_add' := by
      intro x y
      apply test
      simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,hi]
      <;> ring
    map_smul' := by
      intro a x
      apply test
      simp only [RingHom.id_apply,inner_sub_left,inner_sub_right,
        real_inner_smul_left,real_inner_smul_right,hi]
      <;> ring }
  let I : ℂ →ₗᵢ[ℝ] ℂ := ⟨F,hn⟩
  have hs : Function.Surjective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp I.injective
  refine ⟨LinearIsometryEquiv.ofSurjective I hs,τ 0,?_⟩
  funext x
  exact (sub_add_cancel (τ x) (τ 0)).symm

def movedTest (L : ℂ ≃ₗᵢ[ℝ] ℂ) (b : ℂ) (φ : C(ℂ,ℝ)) : C(ℂ,ℝ) :=
  ⟨fun y => φ (L.symm (y-b)),φ.continuous.comp
    (L.symm.continuous.comp (continuous_id.sub continuous_const))⟩

theorem moved_test {z b : ℂ} {r : ℝ} (L : ℂ ≃ₗᵢ[ℝ] ℂ) (φ : C(ℂ,ℝ))
    (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Metric.closedBall z r) :
    ContDiff ℝ ∞ (movedTest L b φ) ∧ HasCompactSupport (movedTest L b φ) ∧
      tsupport (movedTest L b φ) ⊆ Metric.closedBall (L z+b) r := by
  have h : tsupport (movedTest L b φ) ⊆ Metric.closedBall (L z+b) r := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro y hy
    have hh := hs (subset_tsupport φ (show φ (L.symm (y-b)) ≠ 0 from hy))
    rw [Metric.mem_closedBall,← L.isometry.dist_eq,L.apply_symm_apply] at hh
    rw [dist_eq_norm] at hh
    rw [Metric.mem_closedBall,dist_eq_norm,show y - (L z+b) = y-b-L z by abel]
    exact hh
  exact ⟨hφ.comp (L.symm.toContinuousLinearEquiv.contDiff.comp
    (contDiff_id.sub contDiff_const)),
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) h,h⟩

theorem germ_integral (hv : ∀ᵐ x ∂area, coordinates x ∈ U →
    v x = extendDisk u (τ (coordinates x))) (φ : C(ℂ,ℝ))
    (hs : Function.support φ ⊆ U) (hd : Function.support φ ⊆ Metric.closedBall (0:ℂ) 4)
    (s : ℝ) (ξ : ℂ) :
    sample φ s ξ v = ∫ z, inner ℂ (planeProbe φ s ξ z) (extendDisk u (τ z)) := by
  have hz : ∀ z ∉ Metric.closedBall (0:ℂ) 4,
      inner ℂ (planeProbe φ s ξ z) (extendDisk u (τ z)) = 0 := by
    intro z hz
    have he : φ z = 0 := by by_contra he; exact hz (hd he)
    simp [planeProbe,he]
  rw [sample,L2.inner_def,← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← coord_area,coord_embed.measurableEmbedding.integral_map]
  apply integral_congr_ae
  filter_upwards [embed_ae area (probe φ s ξ),hv] with x hx he
  rw [hx]
  by_cases h : φ (coordinates x) = 0
  · simp [probe,planeProbe,h]
  rw [he (hs h)]
  rfl

theorem rigid_integral (L : ℂ ≃ₗᵢ[ℝ] ℂ) (b : ℂ) (g : ℂ → ℂ) :
    (∫ z, g (L z+b)) = ∫ z, g z := by
  have he := L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding
    (fun z => g (z+b))
  exact he.trans (integral_add_right_eq_self g b)

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
end
