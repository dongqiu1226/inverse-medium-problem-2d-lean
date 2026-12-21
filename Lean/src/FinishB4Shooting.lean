import FinishB4Orbit

/-! Phase differentiation for arbitrary C² coefficients. Specialize the
Volterra argument from CloseRay to the two-jet space, so continuity of
a shooting derivative never presupposes escape of the nearby metrics. -/
noncomputable section
namespace Helmholtz.Simple.Diff.Smoothing.Disk
open Helmholtz.Data Helmholtz.Interfaces.RayForms Helmholtz.Convexity
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.WFB2.Paths Set Filter MeasureTheory
open OpticalPath (Path Op Mat liftPhase unitEquiv endpoint)
open scoped unitInterval Topology ContDiff
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 3100000
set_option synthInstance.maxSize 512
variable {c : ℝ}
def fieldMap (a : Base c) : C(PhaseState,PhaseState) :=
  ⟨geodesicField (read a), (field_c1 (info a).1).continuous⟩

def residual (a : Base c) (u : Path) : Path :=
  u - integrate ((fieldMap a).comp u)

def coefficients (hp : LinearPeano) (p : Base c × PhaseState) : C(I,Mat) where
  toFun t := fderiv ℝ (geodesicField (read p.1)) (track hp p.1 p.2 t)
  continuous_toFun := (field_d_cont c).comp
    (continuous_const.prodMk (track hp p.1 p.2).continuous)

theorem coefficients_joint (hp : LinearPeano) (hc : 0 < c) :
    Continuous (coefficients hp (c:=c)) := by
  let D : C((Base c × PhaseState) × I, Mat) :=
    ⟨fun p => coefficients hp p.1 p.2,
      (field_d_cont c).comp (continuous_fst.fst.prodMk
        (continuous_eval.comp (((track_cont hp hc).comp continuous_fst).prodMk
          continuous_snd)))⟩
  exact D.curry.continuous

def lin (hp : LinearPeano) (p : Base c × PhaseState) : Op :=
  1 - (integrate : Op) * multiply (coefficients hp p)

theorem lin_unit (hp : LinearPeano) (p : Base c × PhaseState) :
    IsUnit (lin hp p) :=
  volterra_unit _ (norm_nonneg (coefficients hp p)) (act_estimate (coefficients hp p))

theorem inverse_joint (hp : LinearPeano) (hc : 0 < c) :
    Continuous (fun p : Base c × PhaseState => Ring.inverse (lin hp p)) := by
  have h : Continuous (lin hp (c:=c)) :=
    continuous_const.sub ((variational_continuous (E:=PhaseState)).comp
      (coefficients_joint hp hc))
  apply continuous_iff_continuousAt.mpr
  intro p
  have hi : ContinuousAt Ring.inverse (lin hp p) :=
    NormedRing.inverse_continuousAt (R:=Op) (lin_unit hp p).unit
  exact hi.comp h.continuousAt

theorem residual_eq (hp : LinearPeano) (a : Base c) (p : PhaseState) :
    residual a (track hp a p) = liftPhase p := by
  let z := orbit hp a p.1 p.2
  have hz := solves hp a p.1 p.2
  let f := (fieldMap a).comp (track hp a p)
  have hd (s : ℝ) (hs' : s ∈ Icc (0:ℝ) 1) : HasDerivAt z (f (clamp s)) s := by
    rw [clamp_mem hs']
    exact hz.2 s
  apply ContinuousMap.ext
  intro t
  change z t - integrate f t = p
  rw [integrate_derivative z f hd t,sub_sub_cancel]
  exact hz.1

theorem residual_smooth (a : Base c) :
    ContDiff ℝ 1 (residual a) := by
  have h : ContDiff ℝ 1 ((fieldMap a).comp : Path → Path) := by
    simpa using! Helmholtz.WFB1.Paths.compose_regular 1 (fieldMap a)
      (by simpa using! field_c1 (info a).1)
  exact contDiff_id.sub ((integrate : Op).contDiff.comp h)

theorem residual_deriv (hp : LinearPeano) (a : Base c) (p : PhaseState) :
    HasFDerivAt (residual a) (lin hp (a,p)) (track hp a p) := by
  let u := track hp a p
  let D : C(PhaseState,Mat) :=
    ⟨fderiv ℝ (geodesicField (read a)),
      (field_c1 (info a).1).continuous_fderiv one_ne_zero⟩
  have hd : HasFDerivAt ((fieldMap a).comp : Path → Path)
      (multiply (D.comp u)) u := by
    refine Helmholtz.WFB1.Paths.eval_derivative
      (L:=fun v : Path => multiply (D.comp v))
      ((multiply (E:=PhaseState)).continuous.comp D.continuous_postcomp).continuousAt ?_
    intro t v
    exact (((field_c1 (info a).1).differentiable one_ne_zero)
      (v t)).hasFDerivAt.comp v
        (ContinuousMap.evalCLM ℝ t : Path →L[ℝ] PhaseState).hasFDerivAt
  exact (hasFDerivAt_id u).sub ((integrate : Op).hasFDerivAt.comp u hd)

theorem path_deriv (hp : LinearPeano) (hfloor : 0 < c) (a : Base c) (p : PhaseState) :
    HasFDerivAt (track hp a) ((Ring.inverse (lin hp (a,p))).comp liftPhase) p := by
  let u := track hp a p
  let R : PhaseState × Path → Path := fun z => residual a z.2 - liftPhase z.1
  have hc : ContDiffAt ℝ 1 R (p,u) :=
    (((residual_smooth a).comp contDiff_snd).sub
      (liftPhase.contDiff.comp contDiff_fst)).contDiffAt
  have hn : (1 : ℕ∞ω) ≠ 0 := one_ne_zero
  have hd := (hc.differentiableAt hn).hasFDerivAt.comp u
    (hasFDerivAt_prodMk_right (𝕜:=ℝ) p u)
  have hu : (fderiv ℝ R (p,u) ∘L ContinuousLinearMap.inr ℝ PhaseState Path).IsInvertible :=
    ⟨unitEquiv _ (lin_unit hp (a,p)), ((residual_deriv hp a p).sub_const (liftPhase p)).unique hd⟩
  have hz : R (p,u) = 0 := sub_eq_zero.mpr (residual_eq hp a p)
  have hcont : Continuous (track hp a) :=
    (track_cont hp hfloor).comp (continuous_const.prodMk continuous_id)
  have he : track hp a =ᶠ[𝓝 p] hc.implicitFunction hn hu := by
    have ht : Tendsto (fun y => (y,track hp a y)) (𝓝 p) (𝓝 (p,u)) :=
      tendsto_id.prodMk_nhds hcont.continuousAt
    filter_upwards [ht.eventually (hc.eventually_apply_eq_iff_implicitFunction hn hu)] with y hy
    exact (hy.mp ((sub_eq_zero.mpr (residual_eq hp a y)).trans hz.symm)).symm
  have hdiff : DifferentiableAt ℝ (track hp a) p :=
    (((hc.contDiffAt_implicitFunction hn hu).differentiableAt hn).hasFDerivAt.congr_of_eventuallyEq he).differentiableAt
  have hL := (residual_deriv hp a p).comp p hdiff.hasFDerivAt
  have heq : residual a ∘ track hp a = liftPhase := funext (residual_eq hp a)
  rw [heq] at hL
  have hmul := hL.unique liftPhase.hasFDerivAt
  have hfinal : fderiv ℝ (track hp a) p = (Ring.inverse (lin hp (a,p))).comp liftPhase := by
    rw [← hmul]
    apply ContinuousLinearMap.ext
    intro v
    change _ = (Ring.inverse (lin hp (a,p)) * lin hp (a,p)) (fderiv ℝ (track hp a) p v)
    rw [Ring.inverse_mul_cancel _ (lin_unit hp (a,p))] <;> rfl
  rw [← hfinal]
  exact hdiff.hasFDerivAt

def velocityDerivative (hp : LinearPeano) (a : Base c) (x v : Plane) : Plane →L[ℝ] Plane :=
  (endpoint.comp ((Ring.inverse (lin hp (a,x,v))).comp liftPhase)).comp
    (ContinuousLinearMap.inr ℝ Plane Plane)

theorem exponential_deriv (hp : LinearPeano) (hc : 0 < c)
    (a : Base c) (x v : Plane) :
    HasFDerivAt (exponential (orbit hp) a x) (velocityDerivative hp a x v) v :=
  (endpoint.hasFDerivAt.comp (x,v) (path_deriv hp hc a (x,v))).comp v
    (hasFDerivAt_prodMk_right (𝕜:=ℝ) x v)

theorem exp_cont (hp : LinearPeano) (hc : 0 < c) :
    Continuous (fun p : Base c × PhaseState => exponential (orbit hp) p.1 p.2.1 p.2.2) :=
  endpoint.continuous.comp (track_cont hp hc)

theorem shot_cont (hp : LinearPeano) (hc : 0 < c) :
    Continuous (fun p : Endpoints (Base c) × Plane =>
      exponential (orbit hp) p.1.1 p.1.2.1 p.2) :=
  (exp_cont hp hc).comp
    (continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk continuous_snd))

theorem shot_deriv_cont (hp : LinearPeano) (hc : 0 < c) :
    Continuous (fun p : Endpoints (Base c) × Plane =>
      fderiv ℝ (exponential (orbit hp) p.1.1 p.1.2.1) p.2) := by
  simp only [fun a x v => (exponential_deriv hp hc a x v).fderiv]
  let q := fun p : Endpoints (Base c) × Plane => (p.1.1,p.1.2.1,p.2)
  have hq : Continuous q :=
    continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk continuous_snd)
  exact (continuous_const.clm_comp (((inverse_joint hp hc).comp hq).clm_comp
    continuous_const)).clm_comp continuous_const

#print axioms shot_deriv_cont
end Helmholtz.Simple.Diff.Smoothing.Disk
end
