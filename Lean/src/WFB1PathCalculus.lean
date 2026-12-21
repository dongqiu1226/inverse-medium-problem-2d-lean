import Mathlib

/-!
Class A, Lemma 5.5, source/main.tex 1640–1659.
Pointwise composition of a C^n function with continuous paths has the
same regularity as a map of normed spaces. This avoids losing a spatial
derivative when evaluating curvature along a normalized geodesic.
-/
noncomputable section
namespace Helmholtz.WFB1.Paths
open Set Filter Metric
open scoped Topology ContDiff unitInterval
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem eval_derivative {f : E → C(I,F)} {L : E → E →L[ℝ] C(I,F)} {x : E}
    (hc : ContinuousAt L x)
    (h : ∀ t : I, ∀ z : E, HasFDerivAt (fun y ↦ f y t)
      ((ContinuousMap.evalCLM ℝ t).comp (L z)) z) : HasFDerivAt f (L x) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have he : ∀ᶠ z in 𝓝 x, ‖L z - L x‖ < ε := by
    filter_upwards [hc (ball_mem_nhds (L x) hε)] with z hz
    exact (dist_eq_norm (L z) (L x)) ▸ (show dist (L z) (L x) < ε from hz)
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp he
  filter_upwards [ball_mem_nhds x hδ] with y hy
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro t
  let M := fun z ↦ (ContinuousMap.evalCLM ℝ t).comp (L z)
  have hM (z) (hz : z ∈ ball x δ) : ‖M z - M x‖ ≤ ε := by
    apply ContinuousLinearMap.opNorm_le_bound _ hε.le
    intro v
    have hh : ‖L z - L x‖ ≤ ε := (show ‖L z - L x‖ < ε from hb hz).le
    exact (((L z - L x) v).norm_coe_le_norm t).trans
      (((L z - L x).le_opNorm v).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _)))
  exact (convex_ball x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f:=fun z ↦ f z t) (f':=M) (fun z _ ↦ (h t z).hasFDerivWithinAt)
    hM (mem_ball_self hδ) hy

def actLinear : C(I,E →L[ℝ] F) →ₗ[ℝ] C(I,E) →ₗ[ℝ] C(I,F) where
  toFun A :=
    { toFun := fun v ↦ ⟨fun t ↦ A t (v t), A.continuous.clm_apply v.continuous⟩
      map_add' := by intro v w; ext t; exact map_add (A t) (v t) (w t)
      map_smul' := by intro a v; ext t; exact map_smul (A t) a (v t) }
  map_add' := by intro A B; ext v t; rfl
  map_smul' := by intro a A; ext v t; rfl

def act : C(I,E →L[ℝ] F) →L[ℝ] C(I,E) →L[ℝ] C(I,F) :=
  LinearMap.mkContinuous₂ (E:=C(I,E →L[ℝ] F)) (F:=C(I,E)) (G:=C(I,F))
    (σ₁₃:=RingHom.id ℝ) (σ₂₃:=RingHom.id ℝ) actLinear 1 fun A v ↦ by
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    exact ((A t).le_opNorm (v t)).trans
      (mul_le_mul (A.norm_coe_le_norm t) (v.norm_coe_le_norm t) (norm_nonneg (v t)) (norm_nonneg A))

theorem compose_regular (n : ℕ) (g : C(E,F)) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (g.comp : C(I,E) → C(I,F)) := by
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact g.continuous_postcomp
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_hasFDerivAt] at hg ⊢
    obtain ⟨d,hd,he⟩ := hg
    let A : C(E,E →L[ℝ] F) := ⟨d,hd.continuous⟩
    have ha := ih A hd
    let T : C(I,E →L[ℝ] F) →L[ℝ] C(I,E) →L[ℝ] C(I,F) := act
    have ht : ContDiff ℝ n T := ContinuousLinearMap.contDiff (𝕜:=ℝ)
      (E:=C(I,E →L[ℝ] F)) (F:=C(I,E) →L[ℝ] C(I,F)) T
    have hl : ContDiff ℝ n (fun x : C(I,E) ↦ T (A.comp x)) := ht.comp ha
    refine ⟨_,hl,fun x ↦ eval_derivative hl.continuous.continuousAt ?_⟩
    intro t z
    exact (he (z t)).comp z (ContinuousMap.evalCLM ℝ t : C(I,E) →L[ℝ] E).hasFDerivAt

#print axioms eval_derivative
#print axioms compose_regular
end Helmholtz.WFB1.Paths
end
