import FinishB3Field

/-! On each prescribed phase ball choose a common tube in path
space. The inverse derivative is evaluated on a compact set of units
provided by the closed prior and the Volterra uniqueness theorem. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Interfaces.RayForms.OpticalPath
open Helmholtz.WFB2.Paths (integrate)
open Helmholtz.P1S5Prior (Param media compact_family)
open Set Filter Metric
open scoped Topology ContDiff unitInterval
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

variable {S : Set Medium} {n : ℕ} {β : ℝ}

theorem MetricJets.residual (h : MetricJets S (n+1) β)
    (hs : SimpleFamily S) (hne : S.Nonempty) (hb : 0 ≤ β) (hu : β ≤ 1) (R : ℝ) :
    Jets n β (ball 0 R) (fun i : S => OpticalPath.residual hs (index hs i)) := by
  let u := fun i : S => fieldMap hs (index hs i)
  have a : Jets n β (ball 0 R) (fun i : S => ⇑(u i)) := by
    change Jets n β (ball 0 R) (fun i : S => geodesicField (media hs (index hs i)))
    simp only [in_family]
    exact h.field hs hne hb hu R
  have b (i : S) : ContDiff ℝ n (u i) := by
    change ContDiff ℝ n (geodesicField (media hs (index hs i)))
    rw [in_family]
    exact h.field_reg i
  exact (Jets.ball R hb hu).sub isOpen_ball
    ((a.paths hb b).linear isOpen_ball (integrate : OpticalPath.Op))

def propagate (L : OpticalPath.Op) := (Ring.inverse L).comp liftPhase

theorem propagate_regular (L : OpticalPath.Op) (h : IsUnit L) :
    ContDiffAt ℝ ∞ propagate L := by
  have hi : ContDiffAt ℝ ∞ Ring.inverse L := contDiffAt_ringInverse (R:=OpticalPath.Op) ℝ h.unit
  exact hi.clm_comp (contDiffAt_const (c:=liftPhase))

theorem MetricJets.trajectory (h : MetricJets S (n+2) β)
    (hs : SimpleFamily S) (hne : S.Nonempty) (hb : 0 ≤ β) (hu : β ≤ 1) (R : ℝ) :
    Jets (n+1) β (ball 0 R) (fun i : S => phasePath hs (index hs i)) := by
  letI : CompactSpace (Param S) := isCompact_iff_compactSpace.mp (compact_family hs)
  let K := (univ : Set (Param S)) ×ˢ closedBall (0:PhaseState) R
  have hk : IsCompact K := isCompact_univ.prod (isCompact_closedBall _ _)
  obtain ⟨V,hV,hp⟩ := fixed_compact hk (phase_path_continuous hs hne).continuousOn
  have hl : Continuous (lin hs) :=
    continuous_const.sub ((Helmholtz.WFB2.Paths.variational_continuous (E:=PhaseState)).comp
      (coefficients_joint hs hne))
  have hu' (i : S) (x : PhaseState) (hx : x ∈ ball 0 R) :
      (index hs i,x) ∈ K := ⟨mem_univ _,ball_subset_closedBall hx⟩
  refine Jets.bootstrap (Q:=propagate) isOpen_ball (convex_ball _ _) hb hu
    (fun i x hx => hp (hu' i x hx)) ⟨V,hV.le,fun i x hx =>
      (mem_ball_zero_iff.mp (hp (hu' i x hx))).le⟩
    (h.residual hs hne hb hu V) (hk.image hl) ?_ ?_ ?_
  · intro i x hx
    rw [(residual_deriv hs (index hs i) x).fderiv]
    exact mem_image_of_mem _ (hu' i x hx)
  · rintro _ ⟨p,_,rfl⟩
    exact propagate_regular _ (lin_unit hs p)
  intro i x _
  rw [(residual_deriv hs (index hs i) x).fderiv]
  exact path_deriv hs hne _ _

theorem MetricJets.exponential (h : MetricJets S (n+2) β)
    (hs : SimpleFamily S) (hne : S.Nonempty) (hb : 0 ≤ β) (hu : β ≤ 1) (R : ℝ) :
    Jets (n+1) β (ball 0 R)
      (fun i : S => Incoming.Boundary.Flow.expMap hs (index hs i)) :=
  (h.trajectory hs hne hb hu R).linear isOpen_ball OpticalPath.endpoint

#print axioms MetricJets.exponential
end Helmholtz.Simple.Upper.Uniform
end
