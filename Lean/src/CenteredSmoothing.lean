import SmoothApprox

/- Section 4.5. Cancel the first-order term by reflecting a smooth
weight. This gives a uniform quadratic error for the value, and a
linear error for its derivative, without third derivatives of m. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial

variable {m w : Plane → ℝ} {r C R : ℝ}

def symmetricWeight (w : Plane → ℝ) (z : Plane) := (w z+w (-z))/2

theorem symmetric_local (hw : LocalWeight w r) : LocalWeight (symmetricWeight w) r := by
  have hr : LocalWeight (fun z => w (-z)) r := by
    refine ⟨hw.cont.comp continuous_neg,fun z => hw.nn (-z),?_,?_⟩
    · apply closure_minimal _ isClosed_closedBall
      intro z hz
      rw [mem_closedBall,dist_zero_right,← norm_neg z]
      exact hw.radius hz
    rw [integral_neg_eq_self]
    exact hw.mass
  refine ⟨(hw.cont.add hr.cont).div_const 2,?_,?_,?_⟩
  · intro z
    exact div_nonneg (add_nonneg (hw.nn _) (hw.nn _)) (by norm_num)
  · apply closure_minimal _ isClosed_closedBall
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    by_contra! h
    have h₀ : w z = 0 := by
      by_contra hn
      exact (not_lt_of_ge (hw.radius hn)) h
    have h₁ : w (-z) = 0 := by
      by_contra hn
      exact (not_lt_of_ge (hr.radius (z := z) hn)) h
    exact hz (by simp [symmetricWeight,h₀,h₁])
  unfold symmetricWeight
  rw [integral_div,integral_add hw.integrable hr.integrable,hw.mass,hr.mass]
  norm_num

theorem even_kernel {r : ℝ} (hr : 0 < r) :
    ∃ w : Plane → ℝ, LocalWeight w r ∧ ContDiff ℝ ∞ w ∧ ∀ z, w (-z) = w z := by
  obtain ⟨w,h,hs⟩ := weight_exists hr
  refine ⟨symmetricWeight w,symmetric_local h,?_,?_⟩
  · exact (hs.add (hs.comp contDiff_id.neg)).div_const 2
  intro z
  simp only [symmetricWeight,neg_neg,add_comm]

theorem odd_average_zero (he : ∀ z, w (-z) = w z) {f : Plane → ℝ}
    (hf : ∀ z, f (-z) = -f z) : average w f = 0 := by
  let u := fun z => w z • f z
  have h₁ : (fun z => u (-z)) = fun z => -u z := by
    funext z
    simp only [u,he,hf,smul_neg]
  have h₂ : (∫ z : Plane, u (-z)) = ∫ z : Plane, u z := integral_neg_eq_self u volume
  rw [h₁,integral_neg] at h₂
  change (∫ z : Plane, u z) = 0
  linarith

theorem quadratic_smoothed (hw : LocalWeight w r) (he : ∀ z, w (-z) = w z)
    (hm : Coefficient m C) (x : Plane) :
    |smoothValue w m x-m x| ≤ C*r^2 := by
  let F := fun z => fderiv ℝ m x (-z)
  have hc : Continuous F := (fderiv ℝ m x).continuous.comp continuous_neg
  have h₀ : average w F = 0 := odd_average_zero he (fun z => by simp [F])
  rw [smoothValue,hw.sub_const (hm.val_shift x)]
  have hv : ‖average w (fun z => m (x-z)-m x) - average w F‖ ≤ C*r^2 := by
    rw [hw.sub (f := fun z => m (x-z)-m x) ((hm.val_shift x).sub continuous_const) hc]
    apply hw.norm_bound (((hm.val_shift x).sub continuous_const).sub hc)
    intro z hz
    have ht := quadraticTaylor hm.cp.le hm.diff hm.lip x (x-z)
    rw [show x-z-x = -z by abel,norm_neg] at ht
    rw [Real.norm_eq_abs]
    exact ht.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hz 2) hm.cp.le)
  rwa [h₀,sub_zero,Real.norm_eq_abs] at hv

theorem smooth_second_order (hm : Coefficient m C) (hf : flatOutside m R) (hr : 0 < r) :
    ∃ n : Plane → ℝ, ContDiff ℝ ∞ n ∧ Coefficient n C ∧ flatOutside n (R+r) ∧
      C1Close m n (C*r) ∧ (∀ x, |n x-m x| ≤ C*r^2) := by
  obtain ⟨w,hw,hs,he⟩ := even_kernel hr
  exact ⟨smoothValue w m,smoothed_smooth hw hs hm.diff.continuous,
    smoothed_coefficient hw hm,smoothed_support hw hf,smoothed_close hw hm,
    quadratic_smoothed hw he hm⟩

#print axioms symmetric_local
#print axioms even_kernel
#print axioms odd_average_zero
#print axioms quadratic_smoothed
#print axioms smooth_second_order
end Helmholtz.Concentration.Virial
end
