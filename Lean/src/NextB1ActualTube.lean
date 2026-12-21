import NextB1Calibration

/-! Construct the tube over the entire arclength plane from genuine
two-point geodesics. This removes independent minimization and boundary
regularity assumptions, including at coincident endpoints. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Prior
open Helmholtz.Convexity (solution components)
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint)
open Helmholtz.Simple.OpticalVariation (disk)
open Helmholtz.Simple.OpticalComparison (travel Allowed)
open Helmholtz.Simple.Rigidity (time Away)
open scoped Topology Real ContDiff
set_option maxHeartbeats 2600000

variable {b R : ℝ} {n : Medium} {x y : Plane}

def B (b : ℝ) (z : ArcPair) := (boundaryPoint b z.1,boundaryPoint b z.2)
def arcs (b : ℝ) (n : Medium) : OpticalComparison.Rays :=
  fun s t => path n (boundaryPoint b s) (boundaryPoint b t)

theorem B_smooth (b : ℝ) : ContDiff ℝ 3 (B b) := by
  have hr : ContDiff ℝ 3 (boundaryPoint b) := by
    rw [show boundaryPoint b = fun t => b • radial (t/b) from
      funext fun _ => (position_eq _ _).symm]
    unfold radial
    fun_prop
  exact (hr.comp contDiff_fst).prodMk (hr.comp contDiff_snd)

theorem on_boundary (hb : 1 < b) (s : ℝ) : boundaryPoint b s ∈ disk b :=
  mem_closedBall_zero_iff.mpr (PhaseLift.Single.boundary_radius (zero_lt_one.trans hb) s).le

theorem B_open (hb : 1 < b) (hR : b < R) (z : ArcPair) : B b z ∈ Flow.openPairs R :=
  ⟨closedBall_subset_ball hR (on_boundary hb _),closedBall_subset_ball hR (on_boundary hb _)⟩

theorem SmoothDisk.between (h : SmoothDisk n R) (hb : 1 < b) (hR : b < R) (s t : ℝ) :
    ValidPair n b (boundaryPoint b s) (boundaryPoint b t) :=
  ⟨smaller h.simple hb.le hR.le,mem_closedBall_zero_iff.mp (on_boundary hb _),
    mem_closedBall_zero_iff.mp (on_boundary hb _)⟩

theorem SmoothDisk.allowed (h : SmoothDisk n R) (hb : 1 < b) (hR : b < R) (s t : ℝ) :
    Allowed b s t (arcs b n s t) := by
  have hv := h.between hb hR s t
  exact ⟨hv.c1,hv.start.trans (arc_point _ _).symm,hv.stop.trans (arc_point _ _).symm,
    fun _ ht => mem_closedBall_zero_iff.mpr (hv.inside ht)⟩

theorem SmoothDisk.travel (h : SmoothDisk n R) (hb : 1 < b) (hR : b < R) :
    OpticalComparison.travel n (arcs b n) = time b n.n := by
  funext s t
  exact (h.between hb hR s t).length.trans
    (h.minimum hb.le hR (on_boundary hb s) (on_boundary hb t)).symm

theorem SmoothDisk.velocity (h : SmoothDisk n R) (hb : 1 < b) (hR : b < R) :
    V (arcs b n) = Function.uncurry (Boundary.velocity n) ∘ B b := by
  funext z
  exact (components (h.between hb hR z.1 z.2).sol 0).1.deriv

theorem SmoothDisk.launch_three (h : SmoothDisk n R) (hb : 1 < b) (hR : b < R) :
    ContDiff ℝ 3 (V (arcs b n)) := by
  rw [h.velocity hb hR]
  exact contDiff_iff_contDiffAt.mpr fun z =>
    (h.launch (B b z) (B_open hb hR z)).comp z (B_smooth b).contDiffAt

theorem SmoothDisk.tube_three (h : SmoothDisk n R) (hb : 1 < b) (hR : b < R) :
    ContDiff ℝ 3 (tube (arcs b n)) := by
  have hd : ContDiff ℝ 3 (fun q : ArcPair × ℝ => (B b q.1,q.2)) :=
    ((B_smooth b).comp contDiff_fst).prodMk contDiff_snd
  exact contDiff_iff_contDiffAt.mpr fun q =>
    (h.path (B b q.1,q.2) (B_open hb hR q.1)).comp (f := fun z : ArcPair × ℝ => (B b z.1,z.2)) q hd.contDiffAt

theorem SmoothDisk.actual (h : SmoothDisk n R) (hb : 1 < b) (hR : b < R) :
    Tube b n (arcs b n) := by
  refine tube_of_distance hb h.simple.2.1 (h.allowed hb hR) (h.travel hb hR) ?_
    ((h.launch_three hb hR).of_le (by norm_num))
    ((h.tube_three hb hR).of_le (by norm_num))
  intro s t
  rw [arc_point]
  exact ⟨_,_,(h.between hb hR s t).sol,rfl⟩

theorem SmoothDisk.off_diagonal (h : SmoothDisk n R) (hb : 1 < b) (hR : b < R)
    {s t : ℝ} (he : boundaryPoint b s ≠ boundaryPoint b t) :
    ContDiffAt ℝ 3 (Function.uncurry (time b n.n)) (s,t) := by
  have ht := h.actual hb hR
  have hv := initial_ne_zero ht.minimizer ht.fixed (s:=s) (r:=t)
    (by simpa only [arc_point] using he)
  have hh : Function.uncurry (time b n.n) = fun z => ‖V (arcs b n) z‖ := by
    rw [← h.travel hb hR]
    exact funext fun z => ht.length z
  rw [hh]
  exact (h.launch_three hb hR).contDiffAt.norm ℝ hv

theorem SmoothDisk.away (h : SmoothDisk n R) (hb : 1 < b) (hR : b < R) :
    Away b n.n := fun _ _ he => (h.off_diagonal hb hR he).of_le (by norm_num)

#print axioms SmoothDisk.actual
#print axioms SmoothDisk.away
end Helmholtz.Simple.Upper.Incoming.Boundary
end
