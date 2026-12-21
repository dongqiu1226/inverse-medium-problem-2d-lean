import FinishB3Mixed
import NextB3Compact

/-! §5.6. Joint continuity of the first and second boundary derivatives
on the compactified family. Reverse the shot so that its initial metric
is exactly one. Its velocity never vanishes on the observation cylinder.
The norm is therefore taken in a genuine C³ chart, before differentiating.
There is no differentiability assumption on the compact parameter. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Prior (Param media)
open Helmholtz.P1S5Polar (Joint)
open Helmholtz.Paper.Stationary.Polar (arclength)
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint)
open Adaptive Incoming.Boundary Incoming.Boundary.Flow Incoming.Boundary.Pencil
open Set Filter Metric
open scoped Topology ContDiff
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

variable {S : Set Medium} {hs : SimpleFamily S} {s : Survey} {R : ℝ}

def backwardSite (b : ℝ) (p : Site) : Joint := (boundaryPoint b p.2,p.1)

theorem backward_site (hb : 0 < s.b) (hR : s.b < R) {p : Site} (hp : p ∈ cylinder s.b) :
    backwardSite s.b p ∈ openPairs R :=
  ⟨mem_ball_zero_iff.mpr ((Helmholtz.Simple.PhaseLift.Single.boundary_radius hb _).trans_lt hR),ball_subset_ball hR.le hp.1⟩

theorem Geometry.reversed_time (h : Geometry hs R) (hR : s.b < R)
    (a : Param S) (p : Site) (hp : p ∈ cylinder s.b) :
    full (s.model (media hs a)) 0 p =
      ‖velocity (media hs a) (boundaryPoint s.b p.2) p.1‖ ∧
    velocity (media hs a) (boundaryPoint s.b p.2) p.1 ≠ 0 := by
  have hb := s.hd.trans s.hb
  have ht := Helmholtz.Simple.PhaseLift.Single.boundary_radius (zero_lt_one.trans hb) p.2
  have hd := smooth_disk hs h.inhabited a (h.simple a)
  have hv : ValidPair (media hs a) R (boundaryPoint s.b p.2) p.1 :=
    valid (p:=backwardSite s.b p) hd.simple (backward_site (s:=s) (zero_lt_one.trans hb) hR hp)
  have hne : boundaryPoint s.b p.2 ≠ p.1 := by
    intro he
    rw [he] at ht
    exact (mem_ball_zero_iff.mp hp.1).ne ht
  have heq : distance (media hs a) (boundaryPoint s.b p.2) p.1 =
      ‖velocity (media hs a) (boundaryPoint s.b p.2) p.1‖ := by
    rw [distance,initialSpeed,(media hs a).exterior _ (hb.le.trans_eq ht.symm),
      Real.sqrt_one,one_mul]
  refine ⟨?_,norm_pos_iff.mp ((hv.positive hne).trans_eq heq)⟩
  rw [full,slab,iteratedDeriv_zero]
  exact (hd.minimum hb.le hR (ball_subset_closedBall hp.1) (on_boundary hb p.2)).trans
    (hv.flip.symmetric.trans heq)

theorem Geometry.time_chart (h : Geometry hs R) (hR : s.b < R)
    (z : Param S × Site) (hz : z.2 ∈ cylinder s.b) :
    Helmholtz.Simple.Upper.Incoming.Boundary.Pencil.Chart (familyCode hs) 3 (fun a => full (s.model (media hs a)) 0) z := by
  have hb := zero_lt_one.trans (s.hd.trans s.hb)
  have hg : ContDiffAt ℝ 3 (backwardSite s.b) z.2 := by
    have ha := (arc_jets (ι:=Unit) (n:=3) (ContinuousLinearMap.snd ℝ Plane ℝ)
      hb (le_refl (0:ℝ)) zero_le_one).regular () z.2 (mem_univ _)
    have hu : ContDiffAt ℝ 3 (fun p : Site => boundaryPoint s.b p.2) z.2 := by
      simpa only [Nat.cast_ofNat] using! ha
    exact hu.prodMk contDiffAt_fst
  have hv := velocity_chart hs h.inhabited h.simple (z:=(z.1,backwardSite s.b z.2))
    (backward_site (s:=s) hb hR hz)
  obtain ⟨H,hH,he⟩ := hv.restrict (g:=backwardSite s.b) (y:=z.2) rfl hg
  have hne : H (embed (familyCode hs) z) ≠ 0 := by
    rw [← he.self_of_nhds]
    exact (h.reversed_time hR z.1 z.2 hz).2
  refine ⟨fun p => ‖H p‖,hH.norm ℝ hne,?_⟩
  filter_upwards [he,(continuous_snd.tendsto z).eventually ((cylinder_open s.b).mem_nhds hz)] with w hw hu
  exact (h.reversed_time hR w.1 w.2 hu).1.trans (congrArg norm hw)

theorem Geometry.slab_chart (h : Geometry hs R) (hR : s.b < R) (j : ℕ) (hj : j ≤ 3) :
    ∀ z : Param S × Site, z.2 ∈ cylinder s.b →
      Helmholtz.Simple.Upper.Incoming.Boundary.Pencil.Chart (familyCode hs) ((3-j:ℕ) : ℕ∞ω) (fun a => full (s.model (media hs a)) j) z := by
  induction j with
  | zero => simpa only [Nat.sub_zero,Nat.cast_ofNat] using h.time_chart hR
  | succ j ih =>
    intro z hz
    have hstep := ih (by omega)
    have hk : ((3-(j+1):ℕ) : ℕ∞ω) + 1 ≤ ((3-j:ℕ) : ℕ∞ω) := by
      exact_mod_cast (show 3-(j+1)+1 ≤ 3-j by omega)
    obtain ⟨H,hH,he⟩ := (hstep z hz).deriv (code_cont hs) hk
    refine ⟨fun p => H p (0,1),hH.clm_apply contDiffAt_const,?_⟩
    filter_upwards [he,(continuous_snd.tendsto z).eventually ((cylinder_open s.b).mem_nhds hz)] with w hw hu
    have hd := (hstep w hu).regular.differentiableAt
      (by exact_mod_cast (show 3-j ≠ 0 by omega))
    exact (full_step (x:=w.2.1) (t:=w.2.2) hd).trans (congrArg (fun L : Site →L[ℝ] ℝ => L (0,1)) hw)

theorem Geometry.joint_slab (h : Geometry hs R) (hR : s.b < R) :
    JointSlab (fun a => s.model (media hs a)) s.D (arclength s.b) := by
  intro j hj i
  let g := fun p : Spot (Param S) => (p.1,(if i then p.2.1.1 else p.2.1.2),p.2.2)
  have hc : Continuous g := by cases i <;> dsimp [g] <;> fun_prop
  intro p hp
  have hg : (g p).2 ∈ cylinder s.b := by
    refine ⟨closedBall_subset_ball s.hb ?_,mem_univ _⟩
    cases i
    · exact hp.2.1.2
    · exact hp.2.1.1
  have ht := (h.slab_chart hR j (hj.2.trans (by decide)) (g p) hg).continuous (code_cont hs)
  exact (ht.comp hc.continuousAt).continuousWithinAt

#print axioms Geometry.slab_chart
#print axioms Geometry.joint_slab
end Helmholtz.Simple.Upper.Uniform
end
