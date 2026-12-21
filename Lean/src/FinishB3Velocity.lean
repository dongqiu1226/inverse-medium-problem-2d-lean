import FinishB3Shoot
import FinishB1Joint

/-! The endpoint velocity enjoys the same quantitative regularity
as the geodesic flow. The inverse matrix is controlled on the C⁴
closure, which does not have to carry any fifth derivatives. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Prior (Param media compact_family)
open Helmholtz.P1S5Polar (Joint)
open Incoming.Boundary Incoming.Boundary.Flow
open Set Filter Metric
open scoped Topology ContDiff
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

variable {S : Set Medium} {R r : ℝ} {hs : SimpleFamily S} {n : ℕ} {β : ℝ}

structure Geometry (hs : SimpleFamily S) (R : ℝ) : Prop where
  inhabited : S.Nonempty
  simple : ∀ a, SimpleDisc (media hs a) R

theorem Geometry.joint (h : Geometry hs R) : VelocityContinuous hs R :=
  velocity_joint hs h.inhabited h.simple

theorem Geometry.disk (h : Geometry hs R) (i : S) : SmoothDisk i.val R := by
  simpa only [in_family] using smooth_disk hs h.inhabited (index hs i) (h.simple _)

theorem Geometry.matrix_range (h : Geometry hs R) (hr : r < R) :
    ∃ V : Set Jacobian, IsCompact V ∧ (∀ L ∈ V, IsUnit L) ∧
      ∀ a, ∀ p ∈ ball (0:Joint) r, matrix hs (a,initial (media hs a) p) ∈ V := by
  letI : CompactSpace (Param S) := isCompact_iff_compactSpace.mp (compact_family hs)
  let K := (univ : Set (Param S)) ×ˢ closedBall (0:Joint) r
  have hk : IsCompact K := isCompact_univ.prod (isCompact_closedBall _ _)
  refine ⟨(matrix hs ∘ sampling hs) '' K,hk.image_of_continuousOn
    ((matrix_continuous hs h.inhabited).comp_continuousOn (h.joint.on_closed hr)),?_,?_⟩
  · rintro _ ⟨⟨a,p⟩,hp,rfl⟩
    have h₁ : p ∈ openPairs R := (openPairs_eq R).symm ▸ closedBall_subset_ball hr hp.2
    exact (differential_inverse h.inhabited (h.simple a) h₁).1
  intro a p hp
  exact ⟨(a,p),⟨mem_univ _,ball_subset_closedBall hp⟩,rfl⟩

theorem Geometry.shoot (h : Geometry hs R) (hr : r < R)
    (hm : MetricJets S (n+2) β) (hb : 0 ≤ β) (hu : β ≤ 1) :
    Jets (n+1) β (ball (0:Joint) r) (fun i : S => initial i.val) := by
  obtain ⟨V,hV,hv⟩ := h.joint.values hr
  obtain ⟨K,hK,hk,hv'⟩ := h.matrix_range hr
  have hf (i : S) : MapsTo (initial i.val) (ball 0 r) (ball 0 V) := by
    simpa only [in_family] using hv (index hs i)
  have ha : Jets (n+1) β (ball 0 V) (fun i : S => shoots hs (index hs i)) :=
    (Jets.dilation V (ContinuousLinearMap.fst ℝ Plane Plane) hb hu).prod
      isOpen_ball (hm.exponential hs h.inhabited hb hu V)
  refine Jets.bootstrap (Q:=Ring.inverse) isOpen_ball (convex_ball _ _) hb hu hf
    ⟨V,hV.le,fun i _ hp => (mem_ball_zero_iff.mp (hf i hp)).le⟩ ha hK ?_ ?_ ?_
  · intro i p hp
    rw [(shoots_derivative hs h.inhabited _ _).fderiv]
    simpa only [in_family] using hv' (index hs i) p hp
  · exact fun L hL => contDiffAt_ringInverse ℝ (hk L hL).unit
  intro i p hp
  rw [(shoots_derivative hs h.inhabited _ _).fderiv]
  have hp' : p ∈ openPairs R := by rw [openPairs_eq]; exact ball_subset_ball hr.le hp
  simpa only [in_family] using
    (differential_inverse h.inhabited (h.simple (index hs i)) hp').2

theorem Geometry.launch (h : Geometry hs R) (hr : r < R)
    (hm : MetricJets S (n+2) β) (hb : 0 ≤ β) (hu : β ≤ 1) :
    Jets (n+1) β (ball (0:Joint) r) (fun i : S => Function.uncurry (velocity i.val)) :=
  (h.shoot hr hm hb hu).linear isOpen_ball (ContinuousLinearMap.snd ℝ Plane Plane)

theorem Geometry.reversed (h : Geometry hs R) (hr : r < R)
    (hm : MetricJets S (n+2) β) (hb : 0 ≤ β) (hu : β ≤ 1) :
    Jets (n+1) β (ball (0:Joint) r) (fun i : S => fun p => velocity i.val p.2 p.1) := by
  have a := (Jets.dilation (n:=n+1) (ι:=↥S) r (ContinuousLinearMap.snd ℝ Plane Plane) hb hu).prod
    isOpen_ball (Jets.dilation r (ContinuousLinearMap.fst ℝ Plane Plane) hb hu)
  refine (h.launch hr hm hb hu).compose isOpen_ball hb a (a.lip (convex_ball _ _)) ?_
  intro i p hp
  change (p.2,p.1) ∈ ball (0:Joint) r
  simpa only [mem_ball_zero_iff,Prod.norm_def,max_comm] using hp

#print axioms Geometry.launch
end Helmholtz.Simple.Upper.Uniform
end
