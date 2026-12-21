import FinishB3Implicit
import WFB1PathCalculus

/-! Lifting bounded jets to the space of continuous paths. The
operator norm estimate is obtained pointwise on I, so lifting a
field to path space costs no additional derivative. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Set Filter Metric
open Helmholtz.WFB1.Paths (eval_derivative act compose_regular)
open scoped Topology ContDiff unitInterval
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

variable {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {R β : ℝ} {n : ℕ}
  {f : ι → C(E,F)}

theorem in_path_ball {u : C(I,E)} (hu : u ∈ ball 0 R) (t : I) :
    u t ∈ ball 0 R := mem_ball_zero_iff.mpr
  ((u.norm_coe_le_norm t).trans_lt (mem_ball_zero_iff.mp hu))

theorem Step.paths (h : Step β (ball 0 R) (fun i => ⇑(f i))) (hb : 0 ≤ β) :
    Step β (ball 0 R) (fun i => ((f i).comp : C(I,E) → C(I,F))) := by
  obtain ⟨⟨B,hB,b⟩,D,hD,d⟩ := h
  refine ⟨⟨B,hB,fun i u hu => (ContinuousMap.norm_le _ hB).mpr
    (fun t => b i _ (in_path_ball hu t))⟩,D,hD,?_⟩
  intro i u hu v hv
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  exact (d i _ (in_path_ball hu t) _ (in_path_ball hv t)).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) ((u-v).norm_coe_le_norm t) hb) hD)

theorem Jets.paths (h : Jets n β (Metric.ball 0 R) (fun i => ⇑(f i))) (hb : 0 ≤ β)
    (hr : ∀ i, ContDiff ℝ n (f i)) :
    Jets n β (Metric.ball 0 R) (fun i => ((f i).comp : C(I,E) → C(I,F))) := by
  induction n generalizing F with
  | zero =>
    exact Jets.base (fun i _ _ => (compose_regular 0 (f i) (hr i)).contDiffAt)
      (h.step.paths hb)
  | succ n ih =>
    have h₁ (i : ι) : ContDiff ℝ n (fderiv ℝ (f i)) := (hr i).fderiv_right (by simp)
    let A : ι → C(E,E →L[ℝ] F) := fun i => ⟨_,(h₁ i).continuous⟩
    have hv := ih (f:=A) h.derivative h₁
    apply Jets.raise isOpen_ball (h.step.paths hb) (hv.linear isOpen_ball act)
    intro i u _
    refine eval_derivative (L:=fun v : C(I,E) => act ((A i).comp v))
      (act.continuous.comp (A i).continuous_postcomp).continuousAt ?_
    intro t v
    exact ((hr i).differentiable (by exact_mod_cast Nat.succ_ne_zero n)
      (v t)).hasFDerivAt.comp v (ContinuousMap.evalCLM ℝ t : C(I,E) →L[ℝ] E).hasFDerivAt

theorem fixed_compact {X : Type} [TopologicalSpace X] {K : Set X} {g : X → E}
    (hk : IsCompact K) (hg : ContinuousOn g K) :
    ∃ R : ℝ, 0 < R ∧ MapsTo g K (ball 0 R) := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hg
  exact ⟨|C|+1,by positivity,fun p hp => mem_ball_zero_iff.mpr
    (((hC p hp).trans (le_abs_self _)).trans_lt (lt_add_of_pos_right _ one_pos))⟩

theorem Jets.dilation (R : ℝ) (L : E →L[ℝ] F) (hb : 0 ≤ β) (hu : β ≤ 1) :
    Jets n β (Metric.ball (0:E) R) (fun _ : ι => ⇑L) :=
  (Jets.ball R hb hu).linear isOpen_ball L

theorem linear_modulus (s : Set E) (L : E →L[ℝ] F) :
    Modulus 1 s (fun _ : ι => ⇑L) := by
  refine ⟨‖L‖,norm_nonneg _,?_⟩
  intro i x _ y _
  rw [Real.rpow_one,← map_sub]
  exact L.le_opNorm _

end Helmholtz.Simple.Upper.Uniform
end
