import WFB2OrbitPath
import WFB2FieldJoint
import WFB2LinearVolterra
import WFBRayNext
import WFB1PathCalculus
import WFB2MetricVariation
import P1S5Paper55

/- Lemma 5.5. The enlarged radius must precede the medium. The derivative
   with respect to velocity comes from inverting the Volterra operator on
   paths, without differentiating with respect to the compact parameter. -/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.P1S5Prior Helmholtz.Convexity
open Helmholtz.WFB2.Paths Set Filter MeasureTheory
open scoped unitInterval Topology ContDiff
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2200000
variable {S : Set Medium}
namespace OpticalPath

abbrev Path := C(I,PhaseState)
abbrev Op := PathOp PhaseState
abbrev Mat := PhaseState →L[ℝ] PhaseState

def liftPhase : PhaseState →L[ℝ] Path := ContinuousLinearMap.const ℝ I

def fieldMap (hs : SimpleFamily S) (a : Param S) : C(PhaseState,PhaseState) :=
  ⟨geodesicField (media hs a), (field_c1 (media_spec hs a).2.1.2.1).continuous⟩

def residual (hs : SimpleFamily S) (a : Param S) (u : Path) : Path :=
  u - integrate ((fieldMap hs a).comp u)

def coefficients (hs : SimpleFamily S) (p : Param S × PhaseState) : C(I,Mat) where
  toFun t := fderiv ℝ (geodesicField (media hs p.1)) (phasePath hs p.1 p.2 t)
  continuous_toFun := (field_derivative_joint hs).comp
    (continuous_const.prodMk (phasePath hs p.1 p.2).continuous)

theorem coefficients_joint (hs : SimpleFamily S) (hne : S.Nonempty) :
    Continuous (coefficients hs) := by
  let D : C((Param S × PhaseState) × I, Mat) :=
    ⟨fun p => coefficients hs p.1 p.2,
      (field_derivative_joint hs).comp (continuous_fst.fst.prodMk
        (continuous_eval.comp (((phase_path_continuous hs hne).comp continuous_fst).prodMk
          continuous_snd)))⟩
  exact D.curry.continuous

def lin (hs : SimpleFamily S) (p : Param S × PhaseState) : Op :=
  1 - (integrate : Op) * multiply (coefficients hs p)

theorem lin_unit (hs : SimpleFamily S) (p : Param S × PhaseState) :
    IsUnit (lin hs p) :=
  volterra_unit _ (norm_nonneg (coefficients hs p)) (act_estimate (coefficients hs p))

theorem inverse_joint (hs : SimpleFamily S) (hne : S.Nonempty) :
    Continuous (fun p => Ring.inverse (lin hs p)) := by
  have h : Continuous (lin hs) :=
    continuous_const.sub ((variational_continuous (E:=PhaseState)).comp
      (coefficients_joint hs hne))
  apply continuous_iff_continuousAt.mpr
  intro p
  have hi : ContinuousAt Ring.inverse (lin hs p) :=
    NormedRing.inverse_continuousAt (R:=Op) (lin_unit hs p).unit
  exact hi.comp h.continuousAt

theorem residual_eq (hs : SimpleFamily S) (a : Param S) (p : PhaseState) :
    residual hs a (phasePath hs a p) = liftPhase p := by
  let z := canonicalOrbit hs a p.1 p.2
  have hz := canonical_solution hs a p.1 p.2
  let f := (fieldMap hs a).comp (phasePath hs a p)
  have hd (s : ℝ) (hs' : s ∈ Icc (0:ℝ) 1) : HasDerivAt z (f (clamp s)) s := by
    rw [clamp_mem hs']
    exact hz.2 s
  apply ContinuousMap.ext
  intro t
  change z t - integrate f t = p
  rw [integrate_derivative z f hd t,sub_sub_cancel]
  exact hz.1

theorem residual_smooth (hs : SimpleFamily S) (a : Param S) :
    ContDiff ℝ 1 (residual hs a) := by
  have h : ContDiff ℝ 1 ((fieldMap hs a).comp : Path → Path) := by
    simpa using Helmholtz.WFB1.Paths.compose_regular 1 (fieldMap hs a)
      (by simpa using! field_c1 (media_spec hs a).2.1.2.1)
  exact contDiff_id.sub ((integrate : Op).contDiff.comp h)

theorem residual_deriv (hs : SimpleFamily S) (a : Param S) (p : PhaseState) :
    HasFDerivAt (residual hs a) (lin hs (a,p)) (phasePath hs a p) := by
  let u := phasePath hs a p
  let D : C(PhaseState,Mat) :=
    ⟨fderiv ℝ (geodesicField (media hs a)),
      (field_c1 (media_spec hs a).2.1.2.1).continuous_fderiv one_ne_zero⟩
  have hd : HasFDerivAt ((fieldMap hs a).comp : Path → Path)
      (multiply (D.comp u)) u := by
    refine Helmholtz.WFB1.Paths.eval_derivative
      (L:=fun v : Path => multiply (D.comp v))
      ((multiply (E:=PhaseState)).continuous.comp D.continuous_postcomp).continuousAt ?_
    intro t v
    exact (((field_c1 (media_spec hs a).2.1.2.1).differentiable one_ne_zero)
      (v t)).hasFDerivAt.comp v
        (ContinuousMap.evalCLM ℝ t : Path →L[ℝ] PhaseState).hasFDerivAt
  exact (hasFDerivAt_id u).sub ((integrate : Op).hasFDerivAt.comp u hd)

def unitEquiv (L : Op) (h : IsUnit L) : Path ≃L[ℝ] Path where
  toFun := L
  map_add' := map_add L
  map_smul' := map_smul L
  invFun := fun x => (Ring.inverse L : Op) x
  left_inv x := by
    change (Ring.inverse L * L) x = x
    rw [Ring.inverse_mul_cancel _ h]
    rfl
  right_inv x := by
    change (L * Ring.inverse L) x = x
    rw [Ring.mul_inverse_cancel _ h]
    rfl
  continuous_toFun := L.continuous
  continuous_invFun := (Ring.inverse L).continuous

theorem path_deriv (hs : SimpleFamily S) (hne : S.Nonempty) (a : Param S) (p : PhaseState) :
    HasFDerivAt (phasePath hs a) ((Ring.inverse (lin hs (a,p))).comp liftPhase) p := by
  let u := phasePath hs a p
  let R : PhaseState × Path → Path := fun z => residual hs a z.2 - liftPhase z.1
  have hc : ContDiffAt ℝ 1 R (p,u) :=
    (((residual_smooth hs a).comp contDiff_snd).sub
      (liftPhase.contDiff.comp contDiff_fst)).contDiffAt
  have hn : (1 : ℕ∞ω) ≠ 0 := one_ne_zero
  have hd := (hc.differentiableAt hn).hasFDerivAt.comp u
    (hasFDerivAt_prodMk_right (𝕜:=ℝ) p u)
  have hu : (fderiv ℝ R (p,u) ∘L ContinuousLinearMap.inr ℝ PhaseState Path).IsInvertible :=
    ⟨unitEquiv _ (lin_unit hs (a,p)), ((residual_deriv hs a p).sub_const (liftPhase p)).unique hd⟩
  have hz : R (p,u) = 0 := sub_eq_zero.mpr (residual_eq hs a p)
  have hcont : Continuous (phasePath hs a) :=
    (phase_path_continuous hs hne).comp (continuous_const.prodMk continuous_id)
  have he : phasePath hs a =ᶠ[𝓝 p] hc.implicitFunction hn hu := by
    have ht : Tendsto (fun y => (y,phasePath hs a y)) (𝓝 p) (𝓝 (p,u)) :=
      tendsto_id.prodMk_nhds hcont.continuousAt
    filter_upwards [ht.eventually (hc.eventually_apply_eq_iff_implicitFunction hn hu)] with y hy
    exact (hy.mp ((sub_eq_zero.mpr (residual_eq hs a y)).trans hz.symm)).symm
  have hdiff : DifferentiableAt ℝ (phasePath hs a) p :=
    (((hc.contDiffAt_implicitFunction hn hu).differentiableAt hn).hasFDerivAt.congr_of_eventuallyEq he).differentiableAt
  have hL := (residual_deriv hs a p).comp p hdiff.hasFDerivAt
  have heq : residual hs a ∘ phasePath hs a = liftPhase := funext (residual_eq hs a)
  rw [heq] at hL
  have hmul := hL.unique liftPhase.hasFDerivAt
  have hfinal : fderiv ℝ (phasePath hs a) p = (Ring.inverse (lin hs (a,p))).comp liftPhase := by
    rw [← hmul]
    apply ContinuousLinearMap.ext
    intro v
    change _ = (Ring.inverse (lin hs (a,p)) * lin hs (a,p)) (fderiv ℝ (phasePath hs a) p v)
    rw [Ring.inverse_mul_cancel _ (lin_unit hs (a,p))]
    rfl
  rw [← hfinal]
  exact hdiff.hasFDerivAt

def endpoint : Path →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ Plane Plane).comp (ContinuousMap.evalCLM ℝ (1:I))

def velocityDerivative (hs : SimpleFamily S) (a : Param S) (x v : Plane) : Plane →L[ℝ] Plane :=
  (endpoint.comp ((Ring.inverse (lin hs (a,x,v))).comp liftPhase)).comp
    (ContinuousLinearMap.inr ℝ Plane Plane)

theorem exponential_deriv (hs : SimpleFamily S) (hne : S.Nonempty)
    (a : Param S) (x v : Plane) :
    HasFDerivAt (exponential (canonicalOrbit hs) a x) (velocityDerivative hs a x v) v :=
  (endpoint.hasFDerivAt.comp (x,v) (path_deriv hs hne a (x,v))).comp v
    (hasFDerivAt_prodMk_right (𝕜:=ℝ) x v)

theorem enlarged (hs : SimpleFamily S) (hne : S.Nonempty) :
    ∃ b : ℝ, 1 < b ∧ ∀ a, SimpleDisc (media hs a) b := by
  refine enlarged_disc_of_velocity_derivative hs hne (canonicalOrbit hs)
    (canonical_solution hs) (fun a x v => (exponential_deriv hs hne a x v).differentiableAt) ?_
  simp only [fun a x v => (exponential_deriv hs hne a x v).fderiv]
  let q := fun p : Endpoints (Param S) × Plane => (p.1.1,p.1.2.1,p.2)
  have hq : Continuous q :=
    continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk continuous_snd)
  exact (continuous_const.clm_comp (((inverse_joint hs hne).comp hq).clm_comp
    continuous_const)).clm_comp continuous_const

end OpticalPath

open Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Polar (Coeffs VariableArea)
open Helmholtz.Simple

/-- No enlarged-disc assumption or metric-variation estimate.
    The polar coefficients, charts and launch geometry remain to be constructed. -/
theorem uniform_ray_from_charts (hs : SimpleFamily S) (hne : S.Nonempty)
    (charts : ∀ b : ℝ, 1 < b → (∀ a, SimpleDisc (media hs a) b) →
      ∃ r s c B : ℝ, 1 < r ∧ r < b ∧ r < s ∧ 0 < c ∧
      ∃ H : Param S → Coeffs, (∀ a, (H a).OnDisk s c B) ∧
      (@VariableArea (Param S) (TopologicalSpace.metrizableSpaceMetric _) s H) ∧
      (∀ a, RawChart (media hs a) r b (actualFlow b) (actualExit b) (H a)) ∧
      ∃ (E : Param S → EndpointChange b) (X : Param S → Cylinder) (T : Param S → ℝ),
      (∀ a, CylinderChart (X a) (E a) (media hs a) (actualFlow b) (actualExit b) (T a)) ∧
      (∀ a, BoundaryLaunchFamily b (media hs a)) ∧
      (∀ a, ∃ γ p, BoundaryGeometry b (media hs a) γ p ∧
        AffineParameter (X a) (T a) (media hs a) γ)) :
    ∃ b C : ℝ, 1 < b ∧ 0 < C ∧ ∀ n ∈ S, ∀ v : Contrast, Supported v →
      ∀ f : Plane → ℝ, Measurable f → f =ᵐ[volume] (v : Plane → ℝ) →
      (∀ᵐ q ∂incomingMeasure b, IntegrableOn
        (fun t => f (actualFlow b n q t).1 / n.n (actualFlow b n q t).1) (Icc 0 (actualExit b n q))) ∧
      MemLp (rayIntegral n (actualFlow b) (actualExit b) f) 2 (incomingMeasure b) ∧
      negativeHalf v ≤ C * raySize b n f := by
  obtain ⟨b,hb,hdisc⟩ := OpticalPath.enlarged hs hne
  obtain ⟨r,s,c,B,hr,hrb,hrs,hc,H,hg,ha,hp,E,X,T,hx,hl,hm⟩ := charts b hb hdisc
  have geom : ∀ a, ∃ γ p, BoundaryGeometry b (media hs a) γ p ∧
      MetricVariations b (media hs a) γ ∧ AffineParameter (X a) (T a) (media hs a) γ := by
    intro a
    obtain ⟨γ,p,g,t⟩ := hm a
    exact ⟨γ,p,g,metric_variations_of_launch hs a hb g.1 g.2.1 (hl a),t⟩
  obtain ⟨C,hC,h⟩ := lemma_5_5 hs hr hrb hdisc hrs hc H hg ha hp E X T hx geom
  exact ⟨b,C,hb,hC,h⟩
end Helmholtz.Interfaces.RayForms
end
