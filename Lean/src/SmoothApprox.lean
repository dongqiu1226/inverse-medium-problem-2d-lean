import AveragedCoefficient

/- Fixed-support C¹,¹ approximation. The kernel calculus used for
smoothness is isolated from the uniform first-jet estimates. The
coefficient bound is preserved, including the reciprocal bound. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial

theorem weight_exists {r : ℝ} (hr : 0 < r) :
    ∃ w : Plane → ℝ, LocalWeight w r ∧ ContDiff ℝ ∞ w := by
  let b : ContDiffBump (0:Plane) := ⟨r/2,r,by linarith,by linarith⟩
  let a := ∫ z : Plane, b z
  have ha : 0 < a := b.integral_pos
  let w := fun z => a⁻¹ * b z
  have hsm : ContDiff ℝ ∞ w := contDiff_const.mul b.contDiff
  refine ⟨w,⟨hsm.continuous,?_,?_,?_⟩,hsm⟩
  · exact fun z => mul_nonneg (inv_nonneg.mpr ha.le) (b.nonneg' z)
  · have hb : tsupport b = closedBall (0:Plane) r := b.tsupport_eq
    rw [← hb]
    apply closure_mono
    intro z hz he
    apply hz
    change b z = 0 at he
    simp [w,he]
  · unfold w
    rw [integral_const_mul]
    exact inv_mul_cancel₀ ha.ne'

theorem smoothed_smooth {w m : Plane → ℝ} {r : ℝ}
    (hw : LocalWeight w r) (hs : ContDiff ℝ ∞ w) (hm : Continuous m) :
    ContDiff ℝ ∞ (smoothValue w m) := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  change ContDiff ℝ ∞ (MeasureTheory.convolution w m L volume)
  exact hw.compact.contDiff_convolution_left L hs hm.locallyIntegrable

theorem smooth_at_radius {m : Plane → ℝ} {C R r : ℝ}
    (hm : Coefficient m C) (hf : flatOutside m R) (hr : 0 < r) :
    ∃ n : Plane → ℝ, ContDiff ℝ ∞ n ∧ Coefficient n C ∧ flatOutside n (R+r) ∧
      C1Close m n (C*r) := by
  obtain ⟨w,hw,hs⟩ := weight_exists hr
  exact ⟨smoothValue w m,smoothed_smooth hw hs hm.diff.continuous,
    smoothed_coefficient hw hm,smoothed_support hw hf,smoothed_close hw hm⟩

theorem smooth_approx {m : Plane → ℝ} {C R ρ ε : ℝ} (hm : Coefficient m C)
    (hf : flatOutside m R) (hρ : R < ρ) (hε : 0 < ε) :
    ∃ n : Plane → ℝ, ContDiff ℝ ∞ n ∧ Coefficient n C ∧
      flatOutside n ρ ∧ C1Close m n ε := by
  let r := min (ρ-R) (ε/C)
  have hr : 0 < r := lt_min (sub_pos.mpr hρ) (div_pos hε hm.cp)
  have hb : R+r ≤ ρ := by linarith [show r ≤ ρ-R from min_le_left _ _]
  have he : C*r ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ hm.cp).mp (min_le_right _ _)
  obtain ⟨n,hs,hc,ho,h⟩ := smooth_at_radius hm hf hr
  exact ⟨n,hs,hc,fun z hz => ho z (lt_of_le_of_lt hb hz),
    fun z => ⟨(h z).1.trans he,(h z).2.trans he⟩⟩

#print axioms weight_exists
#print axioms smoothed_smooth
#print axioms smooth_at_radius
#print axioms smooth_approx
end Helmholtz.Concentration.Virial
end
