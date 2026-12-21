import NextB1Growth

/-! Regularity of the actual exponential at finite regularity. The
path inverse is taken on C([0,1],Tℝ²), with the compact metric parameter
fixed. The linearized operator is invertible by the Volterra series. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary.Flow
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Prior
open Helmholtz.Convexity (solution components)
open Helmholtz.WFB2.Paths (integrate)
open Helmholtz.Interfaces.RayForms.OpticalPath
  (residual fieldMap Op liftPhase lin unitEquiv lin_unit residual_deriv residual_eq)
open scoped Topology Real ContDiff unitInterval
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

variable {S : Set Medium} {n : Medium} {b : ℝ} {x v y : Plane}

theorem field_three (hn : ContDiff ℝ 4 n.n) :
    ContDiff ℝ 3 (geodesicField n) :=
  contDiff_snd.prodMk (Helmholtz.WFB1.Rays.christoffel_regular hn).neg

theorem residual_three (hs : SimpleFamily S) (a : Param S) :
    ContDiff ℝ 3 (residual hs a) := by
  have h : ContDiff ℝ 3 ((fieldMap hs a).comp : OpticalPath.Path → OpticalPath.Path) :=
    Helmholtz.WFB1.Paths.compose_regular 3 (fieldMap hs a)
      (field_three (media_spec hs a).2.2.1)
  exact contDiff_id.sub ((integrate : OpticalPath.Op).contDiff.comp h)

theorem path_three (hs : SimpleFamily S) (hne : S.Nonempty) (a : Param S) :
    ContDiff ℝ 3 (phasePath hs a) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  let u := phasePath hs a p
  let R : PhaseState × OpticalPath.Path → OpticalPath.Path :=
    fun z => residual hs a z.2 - liftPhase z.1
  have hc : ContDiffAt ℝ 3 R (p,u) :=
    (((residual_three hs a).comp contDiff_snd).sub
      (liftPhase.contDiff.comp contDiff_fst)).contDiffAt
  have hn : (3 : ℕ∞ω) ≠ 0 := by norm_num
  have hd := (hc.differentiableAt hn).hasFDerivAt.comp u
    (hasFDerivAt_prodMk_right (𝕜:=ℝ) p u)
  have hu : (fderiv ℝ R (p,u) ∘L ContinuousLinearMap.inr ℝ PhaseState
      OpticalPath.Path).IsInvertible :=
    ⟨unitEquiv _ (lin_unit hs (a,p)),((residual_deriv hs a p).sub_const (liftPhase p)).unique hd⟩
  have hz : R (p,u) = 0 := sub_eq_zero.mpr (residual_eq hs a p)
  have hcont : Continuous (phasePath hs a) :=
    (phase_path_continuous hs hne).comp (continuous_const.prodMk continuous_id)
  apply (hc.contDiffAt_implicitFunction hn hu).congr_of_eventuallyEq
  have ht : Tendsto (fun y => (y,phasePath hs a y)) (𝓝 p) (𝓝 (p,u)) :=
    tendsto_id.prodMk_nhds hcont.continuousAt
  filter_upwards [ht.eventually (hc.eventually_apply_eq_iff_implicitFunction hn hu)] with y hy
  exact (hy.mp ((sub_eq_zero.mpr (residual_eq hs a y)).trans hz.symm)).symm

def expMap (hs : SimpleFamily S) (a : Param S) (p : PhaseState) :=
  (canonicalOrbit hs a p.1 p.2 1).1

theorem exp_three (hs : SimpleFamily S) (hne : S.Nonempty) (a : Param S) :
    ContDiff ℝ 3 (expMap hs a) :=
  OpticalPath.endpoint.contDiff.comp (path_three hs hne a)

theorem scaled (hs : SimpleFamily S) (a : Param S) (x v : Plane) (t : ℝ) :
    expMap hs a (x,t • v) = (canonicalOrbit hs a x v t).1 := by
  have hv := canonical_solution hs a x (t • v)
  have hw := scale_orbit (canonical_solution hs a x v) t
  have he := phase_uniqueness (media_spec hs a).2.1.2.1 hv.2 hw.2 (hv.1.trans hw.1.symm)
  change (canonicalOrbit hs a x (t • v) 1).1 = _
  rw [he,rescaleOrbit,mul_one]

theorem exp_singular_free (hs : SimpleFamily S) (a : Param S)
    (h : ValidPair (media hs a) b x y) :
    Function.Bijective (fderiv ℝ (fun w => expMap hs a (x,w))
      (velocity (media hs a) x y)) := by
  obtain ⟨F,E,hf,_,_,hd⟩ := h.simple.2.2 x (mem_closedBall_zero_iff.mpr h.left)
  have he : (fun w => expMap hs a (x,w)) = E := by
    funext w
    have hw := (hf w).2.1 _ (canonical_solution hs a x w)
    change (canonicalOrbit hs a x w 1).1 = E w
    rw [hw,(hf w).2.2]
  rw [he]
  apply (hd _ ?_).2
  intro t ht
  rw [← (hf _).2.1 _ h.sol]
  exact h.inside ht

theorem evaluated (hs : SimpleFamily S) (a : Param S)
    (h : ValidPair (media hs a) b x y) :
    expMap hs a (x,velocity (media hs a) x y) = y := by
  have hz := canonical_solution hs a x (velocity (media hs a) x y)
  have he := phase_uniqueness h.simple.2.1 hz.2 h.sol.2 (hz.1.trans h.sol.1.symm)
  exact (congrArg (fun Z : Orbit => (Z 1).1) he).trans h.connected.2

#print axioms path_three
#print axioms exp_singular_free
end Helmholtz.Simple.Upper.Incoming.Boundary.Flow
end
