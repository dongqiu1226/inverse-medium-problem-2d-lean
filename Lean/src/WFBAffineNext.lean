import WFB0Force
import WFB0Comparison

/- The same C² threshold controls both the acceleration and the action comparison.
The Taylor estimate is localized to the intersection with a ball about the base
point, so the constant is uniform even as endpoints approach each other. -/
noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Set Metric

theorem SmallField.flatOnDisk {m : Plane → ℝ} (h : SmallField m) :
    FlatOnDisk m := by
  refine ⟨fun x hx => (h.diff x (K_sub_U hx)).continuousAt.continuousWithinAt,
    fun x hx => h.pos x (K_sub_U hx),
    fun x hx y hy => h.lip y (K_sub_U hy) x (K_sub_U hx), ?_⟩
  intro x hx y hy
  let S := U ∩ closedBall x ‖y-x‖
  have hc : Convex ℝ S := (convex_ball _ _).inter (convex_closedBall _ _)
  have h₁ : x ∈ S := ⟨K_sub_U hx,mem_closedBall_self (norm_nonneg _)⟩
  have h₂ : y ∈ S := ⟨K_sub_U hy,mem_closedBall.mpr (by rw [dist_eq_norm])⟩
  have hl (z : Plane) (hz : z ∈ S) :
      ‖fderiv ℝ m z - fderiv ℝ m x‖ ≤ ‖y-x‖ / 1024 := by
    have hd := mem_closedBall.mp hz.2
    rw [dist_eq_norm] at hd
    exact (h.lipD z hz.1 x h₁.1).trans (div_le_div_of_nonneg_right hd (by norm_num))
  have hr := hc.norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => h.diff z hz.1) hl h₁ h₂
  rw [Real.norm_eq_abs] at hr
  exact hr.trans_eq (by ring)

theorem NearFlat.flatOnDisk {M : MetricFamily} {r : ℕ} (hr : 2 ≤ r)
    (hf : NearFlat (1/1024) M) (hM : WindowC (r+1) M) :
    ∀ u ∈ Window, FlatOnDisk (familyAt M u) :=
  fun _ hu => (NearFlat.small hr hf hM hu).flatOnDisk

#print axioms SmallField.flatOnDisk
#print axioms NearFlat.flatOnDisk
end Helmholtz.Concentration.BTwo.Ge
end
