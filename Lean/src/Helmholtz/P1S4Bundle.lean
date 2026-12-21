import Helmholtz.Interfaces

/-! Lemma 4.2, lines 895–898, C. Smoothness in the sup norm
over a compact momentum set. The derivative of the bundled map
is the family of derivatives with the parameter kept fixed. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Helmholtz.P1S4Bundle
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

variable {X E F G : Type} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

def transpose : C(X,E →L[ℝ] G) →L[ℝ] E →L[ℝ] C(X,G) := by
  let A : C(X,E →L[ℝ] G) →ₗ[ℝ] E →ₗ[ℝ] C(X,G) :=
    { toFun := fun f =>
        { toFun := fun u => ⟨fun x => f x u,f.continuous.clm_apply continuous_const⟩
          map_add' := by intro u v; ext x; exact (f x).map_add _ _
          map_smul' := by intro a v; ext x; exact (f x).map_smul _ _ }
      map_add' := by intro f g; ext u x; rfl
      map_smul' := by intro a f; ext u x; rfl }
  refine LinearMap.mkContinuous₂ (E:=C(X,E →L[ℝ] G)) (F:=E) (G:=C(X,G))
    (σ₁₃:=RingHom.id ℝ) (σ₂₃:=RingHom.id ℝ) A 1 ?_
  intro f u
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  exact ((f x).le_opNorm u).trans (mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x)
    (norm_nonneg _))

theorem transpose_apply (f : C(X,E →L[ℝ] G)) (u : E) (x : X) :
    transpose f u x = f x u := rfl

def bundle (K : Set F) (f : E → F → G) (hc : Continuous (Function.uncurry f))
    (x : E) : C(K,G) :=
  ⟨fun y => f x y,(hc.comp (continuous_const.prodMk continuous_subtype_val))⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] in
theorem bundle_apply (K : Set F) (f : E → F → G) (hc : Continuous (Function.uncurry f))
    (x : E) (y : K) : bundle K f hc x y = f x y := rfl

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] in
theorem continuous {K : Set F} {f : E → F → G}
    (hc : Continuous (Function.uncurry f)) : Continuous (bundle K f hc) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

def partialD (f : E → F → G) (x : E) (y : F) : E →L[ℝ] G :=
  fderiv ℝ (fun u => f u y) x

theorem partial_smooth {f : E → F → G} (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (Function.uncurry (partialD f)) := by
  let L : E →L[ℝ] E × F := ContinuousLinearMap.inl ℝ E F
  have he : Function.uncurry (partialD f) =
      fun p => (fderiv ℝ (Function.uncurry f) p).comp L := by
    ext ⟨x,y⟩ u
    have hp : HasFDerivAt (fun z => (z,y)) L x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
    have hd := (hf.differentiable (by simp) (x,y)).hasFDerivAt.comp x hp
    exact congrArg (fun g : E →L[ℝ] G => g u) hd.fderiv
  rw [he]
  exact (hf.fderiv_right (by simp)).clm_comp contDiff_const

#print axioms transpose_apply
#print axioms bundle_apply
#print axioms continuous
#print axioms partial_smooth
end Helmholtz.P1S4Bundle
end
