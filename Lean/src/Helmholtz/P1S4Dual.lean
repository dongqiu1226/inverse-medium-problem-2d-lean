import Helmholtz.P1S4RowLip

/-! Lemma 4.2, C. Uniform dual estimates for two translated
ball tests of equal radius. Translation gives the exact center
distance, without an error proportional to the radius. -/
noncomputable section
open Set Metric MeasureTheory Helmholtz.Data Helmholtz.Interfaces
open Helmholtz.P1S4Mean ContinuousLinearMap
open scoped InnerProduct
namespace Helmholtz.P1S4Rows

theorem dual_norm {v : State} {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ f : State, ‖inner ℂ v f‖ ≤ C*‖f‖) : ‖v‖ ≤ C := by
  by_cases hv : v = 0
  · simpa [hv] using hc
  have h := hb v
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _),sq] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hv)

theorem translated (F : Plane → ℂ) (x : Plane) (r : ℝ) :
    (∫ z in closedBall x r, F z) = ∫ z in closedBall 0 r, F (x+z) := by
  rw [← integral_indicator measurableSet_closedBall,← integral_indicator measurableSet_closedBall,
    ← integral_add_left_eq_self ((closedBall x r).indicator F) x]
  apply integral_congr_ae
  filter_upwards with z
  have h : x+z ∈ closedBall x r ↔ z ∈ closedBall 0 r := by
    simp only [mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero]
  by_cases h' : z ∈ closedBall 0 r <;> simp [h,h']

theorem average {F : Plane → ℂ} {v : State} (he : ⇑v =ᵐ[volume] F) (x : Plane) (r : ℝ) :
    inner ℂ (test x r) v = ∫ z in closedBall 0 r, F (x+z) := by
  rw [← translated]
  exact (L2.inner_indicatorConstLp_one _ _ v).trans
    (integral_congr_ae (ae_restrict_of_ae he))

variable {B : Op} {U L r : ℝ}

theorem Rows.test_bound (h : Rows B U L) (hu : 0 ≤ U) (x : Plane) (hr : 0 < r) :
    ‖(B†) (test x r)‖ ≤ U*area r := by
  apply dual_norm (mul_nonneg hu (area_pos hr).le)
  intro f
  obtain ⟨F,he,hf,_⟩ := h f
  rw [adjoint_inner_left,average he x r]
  refine (norm_setIntegral_le_of_norm_le_const (isCompact_closedBall _ _).measure_lt_top
    (fun z _ => hf (x+z))).trans_eq ?_
  rw [volume_eq _ hr]
  ring

theorem Rows.test_diff (h : Rows B U L) (hl : 0 ≤ L) (x y : Plane) (hr : 0 < r) :
    ‖(B†) (test x r) - (B†) (test y r)‖ ≤ L * dist x y * area r := by
  apply dual_norm (mul_nonneg (mul_nonneg hl dist_nonneg) (area_pos hr).le)
  intro f
  obtain ⟨F,he,hf,hg⟩ := h f
  have hc : Continuous F := by
    suffices hF : LipschitzWith ⟨L*‖f‖,mul_nonneg hl (norm_nonneg _)⟩ F from hF.continuous
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro u v
    rw [dist_eq_norm]
    exact (hg u v).trans_eq (by change L*dist u v*‖f‖ = L*‖f‖*dist u v; ring)
  have hi (u : Plane) : Integrable (fun z => F (u+z)) (volume.restrict (closedBall 0 r)) :=
    (hc.comp (continuous_const.add continuous_id)).locallyIntegrable.integrableOn_isCompact
      (isCompact_closedBall _ _)
  rw [inner_sub_left,adjoint_inner_left,adjoint_inner_left,average he x r,average he y r,
    ← integral_sub (hi x) (hi y)]
  have hb (z : Plane) (_ : z ∈ closedBall 0 r) :
      ‖F (x+z) - F (y+z)‖ ≤ L * dist x y * ‖f‖ := by
    simpa only [dist_add_right] using hg (x+z) (y+z)
  refine (norm_setIntegral_le_of_norm_le_const (isCompact_closedBall _ _).measure_lt_top
    hb).trans_eq ?_
  rw [volume_eq _ hr]
  ring

#print axioms dual_norm
#print axioms translated
#print axioms average
#print axioms Rows.test_bound
#print axioms Rows.test_diff
end Helmholtz.P1S4Rows
end
