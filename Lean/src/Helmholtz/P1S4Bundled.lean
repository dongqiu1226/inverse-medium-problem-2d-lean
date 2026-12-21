import Helmholtz.P1S4Bundle

/-! Lemma 4.2, lines 895–898, C. The mean value inequality
in the position variable gives the Fréchet derivative uniformly
in the compact momentum parameter. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Helmholtz.P1S4Bundle
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : Set F} [CompactSpace K] {f : E → F → G}

theorem derivative (hf : ContDiff ℝ ∞ (Function.uncurry f)) (x : E) :
    HasFDerivAt (bundle K f hf.continuous)
      (transpose (bundle K (partialD f) (partial_smooth hf).continuous x)) x := by
  let g := bundle K (partialD f) (partial_smooth hf).continuous
  have hg : Continuous g := continuous (partial_smooth hf).continuous
  have hd (y : F) : Differentiable ℝ (fun u => f u y) :=
    (hf.differentiable (by simp)).comp (differentiable_id.prodMk (differentiable_const y))
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε he
  obtain ⟨δ,hδ,h₁⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x:=x)) ε he
  filter_upwards [ball_mem_nhds x hδ] with u hu
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro y
  change ‖f u y - f x y - partialD f x y (u-x)‖ ≤ ε*‖u-x‖
  refine (convex_ball x δ).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hd y z) ?_ (mem_ball_self hδ) hu
  intro z hz
  have h₂ : ‖g z - g x‖ < ε := by rw [← dist_eq_norm]; exact h₁ hz
  exact ((g z - g x).norm_coe_le_norm y).trans h₂.le

theorem finite (hf : ContDiff ℝ ∞ (Function.uncurry f)) (n : ℕ) :
    ContDiff ℝ n (bundle K f hf.continuous) := by
  induction n generalizing G with
  | zero =>
    exact contDiff_zero.mpr (continuous hf.continuous)
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (derivative hf x).differentiableAt,by simp,?_⟩
    have he : fderiv ℝ (bundle K f hf.continuous) =
        transpose ∘ bundle K (partialD f) (partial_smooth hf).continuous :=
      funext fun x => (derivative hf x).fderiv
    rw [he]
    exact transpose.contDiff.comp (ih (partial_smooth hf))

theorem smooth (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (bundle K f hf.continuous) :=
  contDiff_infty.mpr (finite hf)

#print axioms derivative
#print axioms finite
#print axioms smooth
end Helmholtz.P1S4Bundle
end
