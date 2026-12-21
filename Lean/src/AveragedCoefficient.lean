import LocalWeights

/- The linear term and the second order error are integrated separately.
The derivative identity follows from the Taylor estimate, without
differentiating an integral with an unspecified dominating function. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial

variable {m w : Plane → ℝ} {r C R : ℝ}

def smoothValue (w m : Plane → ℝ) (x : Plane) :=
  average w (fun z => m (x-z))

def smoothJet (w m : Plane → ℝ) (x : Plane) :=
  average w (fun z => fderiv ℝ m (x-z))

theorem Coefficient.grad_cont (hm : Coefficient m C) : Continuous (fderiv ℝ m) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  refine ⟨ε/C,div_pos hε hm.cp,?_⟩
  intro y hy
  rw [dist_eq_norm] at hy ⊢
  apply lt_of_le_of_lt (hm.lip y x)
  rw [mul_comm]
  exact (lt_div_iff₀ hm.cp).mp hy

theorem Coefficient.val_shift (hm : Coefficient m C) (x : Plane) :
    Continuous (fun z => m (x-z)) :=
  hm.diff.continuous.comp (continuous_const.sub continuous_id)

theorem Coefficient.jet_shift (hm : Coefficient m C) (x : Plane) :
    Continuous (fun z => fderiv ℝ m (x-z)) :=
  hm.grad_cont.comp (continuous_const.sub continuous_id)

theorem smoothed_derivative (h : LocalWeight w r) (hm : Coefficient m C) (x : Plane) :
    HasFDerivAt (smoothValue w m) (smoothJet w m x) x := by
  apply hasDerivative_of_quadratic hm.cp
  intro y
  have he : Continuous (fun z => fderiv ℝ m (x-z) (y-x)) :=
    (hm.jet_shift x).clm_apply continuous_const
  rw [smoothValue,smoothValue,smoothJet,average_apply h (hm.jet_shift x),
    h.sub (hm.val_shift y) (hm.val_shift x),h.sub (f := fun z => m (y-z)-m (x-z)) ((hm.val_shift y).sub (hm.val_shift x)) he,
    ← Real.norm_eq_abs]
  apply h.norm_bound (((hm.val_shift y).sub (hm.val_shift x)).sub he)
  intro z _
  rw [Real.norm_eq_abs]
  have ht := quadraticTaylor hm.cp.le hm.diff hm.lip (x-z) (y-z)
  rw [sub_sub_sub_cancel_right] at ht
  exact ht

theorem smoothed_coefficient (h : LocalWeight w r) (hm : Coefficient m C) :
    Coefficient (smoothValue w m) C := by
  have hi (x : Plane) : 1/C ≤ smoothValue w m x := by
    have hu := h.le (show Continuous (fun _ : Plane => 1/C) from continuous_const)
      (hm.val_shift x) (fun z _ => by
        rw [div_le_iff₀ hm.cp,mul_comm]
        exact (div_le_iff₀ (hm.pos _)).mp (hm.inv (x-z)))
    rwa [h.constant] at hu
  have hp (x : Plane) : 0 < smoothValue w m x := (div_pos one_pos hm.cp).trans_le (hi x)
  have hd := smoothed_derivative h hm
  refine ⟨hm.one,fun x => (hd x).differentiableAt,hp,?_,?_,?_,?_⟩
  · intro x
    have h₁ := h.le (hm.val_shift x)
      (show Continuous (fun _ : Plane => C) from continuous_const) (fun z _ => hm.upper (x-z))
    rwa [h.constant] at h₁
  · intro x
    rw [div_le_iff₀ (hp x),mul_comm]
    exact (div_le_iff₀ hm.cp).mp (hi x)
  · intro x
    rw [(hd x).fderiv]
    exact h.norm_bound (hm.jet_shift x) (fun z _ => hm.grad (x-z))
  intro x y
  rw [(hd x).fderiv,(hd y).fderiv,smoothJet,smoothJet,h.sub (hm.jet_shift x) (hm.jet_shift y)]
  apply h.norm_bound ((hm.jet_shift x).sub (hm.jet_shift y))
  intro z _
  have ht := hm.lip (x-z) (y-z)
  rw [sub_sub_sub_cancel_right] at ht
  exact ht

theorem smoothed_support (h : LocalWeight w r) (hf : flatOutside m R) :
    flatOutside (smoothValue w m) (R+r) := by
  intro x hx
  have he : (fun z => w z • m (x-z)) = fun z => w z • (1:ℝ) := by
    funext z
    by_cases hz : w z = 0
    · simp [hz]
    have ho : R < ‖x-z‖ := by
      have ht := norm_add_le (x-z) z
      rw [sub_add_cancel] at ht
      linarith [h.radius hz]
    rw [hf (x-z) ho]
  rw [smoothValue,average,he]
  exact h.constant 1

theorem smoothed_close (h : LocalWeight w r) (hm : Coefficient m C) :
    C1Close m (smoothValue w m) (C*r) := by
  intro x
  constructor
  · rw [abs_sub_comm,← Real.norm_eq_abs,smoothValue,h.sub_const (hm.val_shift x)]
    apply h.norm_bound ((hm.val_shift x).sub continuous_const)
    intro z hz
    rw [Real.norm_eq_abs]
    apply (hm.space _ _).trans
    rw [show x-z-x = -z by abel,norm_neg]
    exact mul_le_mul_of_nonneg_left hz hm.cp.le
  rw [norm_sub_rev,(smoothed_derivative h hm x).fderiv,smoothJet,h.sub_const (hm.jet_shift x)]
  apply h.norm_bound ((hm.jet_shift x).sub continuous_const)
  intro z hz
  apply (hm.lip _ _).trans
  rw [show x-z-x = -z by abel,norm_neg]
  exact mul_le_mul_of_nonneg_left hz hm.cp.le

#print axioms Coefficient.grad_cont
#print axioms Coefficient.val_shift
#print axioms Coefficient.jet_shift
#print axioms smoothed_derivative
#print axioms smoothed_coefficient
#print axioms smoothed_support
#print axioms smoothed_close
end Helmholtz.Concentration.Virial
end
