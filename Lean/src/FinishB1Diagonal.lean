import FinishB1Primitive

/-! Identify the normalized solution with the physical geodesic,
including signed radii and nonunit directions close to the polar
sector. The zero-radius branch is handled before any division. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
open Set Filter Metric MeasureTheory
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces (SimpleDisc)
open Helmholtz.Interfaces.RayForms (acceleration_scale)
open Helmholtz.Interfaces.RayForms.OpticalPath (Path liftPhase)
open Helmholtz.WFB1.Rays (Curve constant shift pairMap phase force
  residual endpoint_right christoffel)
open Helmholtz.WFB2.Paths (integrate)
open Helmholtz.P1S5Polar (Polar Joint)
open Helmholtz.Convexity (accelerationTerm)
open Flow (openPairs)
open scoped Topology ContDiff unitInterval
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

def ends (p : Polar) : Joint := (p.1,endPoint p)

theorem ends_smooth : ContDiff ℝ 4 ends :=
  contDiff_fst.prodMk (by unfold endPoint Helmholtz.P1S5Polar.endpoint; fun_prop)

theorem ends_inside {R T : ℝ} (h : R < T) {p : Polar} (hp : p ∈ sector R) :
    ends p ∈ openPairs T :=
  ⟨mem_ball_zero_iff.mpr (hp.2.1.trans_lt h),mem_ball_zero_iff.mpr (hp.2.2.trans_lt h)⟩

variable {n : Medium} {R : ℝ} {p : Polar} {q : Curve}

def physical (p : Polar) (q : Curve) := pairMap (Helmholtz.WFB1.Rays.position (p,q),p.2.1 • q)

theorem physical_rhs (hn : ContDiff ℝ 4 n.n) (p : Polar) (q : Curve) :
    (fieldPath n (hn.of_le (by norm_num))).comp (physical p q) =
      pairMap (p.2.1 • q,-((p.2.1^2) • force n hn (phase (p,q)))) := by
  ext1 t
  apply Prod.ext
  · rfl
  change -accelerationTerm n (Helmholtz.WFB1.Rays.position (p,q) t) (p.2.1 • q t) =
    -((p.2.1^2) • accelerationTerm n (Helmholtz.WFB1.Rays.position (p,q) t) (q t))
  rw [acceleration_scale]

theorem physical_eq (hn : ContDiff ℝ 4 n.n) (hd : SimpleDisc n R)
    (h : residual n hn (p,q) = 0) :
    physical p q = track hd (p.1,p.2.1 •
      (p.2.2 + p.2.1 • shift (force n hn (phase (p,q))) 0)) := by
  have he : q = constant p.2.2 + p.2.1 • shift (force n hn (phase (p,q))) :=
    sub_eq_zero.mp h
  apply track_unique
  rw [physical_rhs hn,physical,pair_primitive,pair_sub,affine_force he]
  have hx : Helmholtz.WFB1.Rays.position (p,q) - integrate (p.2.1 • q) = constant p.1 := by
    rw [map_smul]
    exact add_sub_cancel_right _ _
  rw [hx,pair_constant]

theorem normalized_velocity (hn : ContDiff ℝ 4 n.n) (hd : SimpleDisc n R)
    (hp : ends p ∈ openPairs R) (h : residual n hn (p,q) = 0) :
    velocity n p.1 (endPoint p) =
      p.2.1 • (p.2.2 + p.2.1 • shift (force n hn (phase (p,q))) 0) := by
  apply shoot_uniq hd hp
  have hh := congrArg (fun z : Path => (z 1).1) (physical_eq hn hd h)
  exact hh.symm.trans (endpoint_right h)

theorem normalized_face (hn : ContDiff ℝ 4 n.n) (h : residual n hn (p,q) = 0)
    (hz : p.2.1 = 0) :
    shift (force n hn (phase (p,q))) 0 = (1/2:ℝ) • accelerationTerm n p.1 p.2.2 := by
  have he : q = constant p.2.2 + p.2.1 • shift (force n hn (phase (p,q))) :=
    sub_eq_zero.mp h
  have hzero (v : Curve) : p.2.1 • v = 0 := by
    rw [hz]
    exact zero_smul ℝ v
  rw [hzero,add_zero] at he
  have hx : Helmholtz.WFB1.Rays.position (p,q) = constant p.1 := by
    change constant p.1 + p.2.1 • integrate q = _
    rw [hzero,add_zero]
  have hF : force n hn (phase (p,q)) = constant (accelerationTerm n p.1 p.2.2) := by
    ext1 t
    change accelerationTerm n (Helmholtz.WFB1.Rays.position (p,q) t) (q t) = _
    rw [hx,he] <;> rfl
  rw [hF,shift_zero,double_constant]

theorem defect_eq (hn : ContDiff ℝ 4 n.n) (hd : SimpleDisc n R)
    (hp : ends p ∈ openPairs R) (h : residual n hn (p,q) = 0) :
    Jets.defect n p = shift (force n hn (phase (p,q))) 0 := by
  rw [Jets.defect]
  split_ifs with hz
  · exact (normalized_face hn h hz).symm
  rw [normalized_velocity hn hd hp h,inv_smul_smul₀ hz,add_sub_cancel_left,inv_smul_smul₀ hz]

#print axioms physical_eq
#print axioms defect_eq
end Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
end
