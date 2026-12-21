import WFB2NoReturn
import WFB2EscapeScale
import WFB2ShootingTube

/-! Lemma 5.5. The remaining enlargement inputs are global ODE
existence and local parameterized shooting charts at unit-disk
chords, not global simplicity beyond the unit disk. -/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.P1S5Prior Helmholtz.Convexity
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
set_option maxHeartbeats 1600000
variable {S : Set Medium} {n : Medium} {x y : Plane}
abbrev OrbitFamily (A : Type*) := A → Plane → Plane → ℝ → PhaseState

def exponential {A : Type*} (Z : OrbitFamily A) (a : A) (x v : Plane) :=
  (Z a x v 1).1

theorem unit_disk_shot {A : Type*} {Z : OrbitFamily A} {a : A}
    (hs : SimpleDisc n 1) (hf : ∀ x v, solution n x v (Z a x v))
    (hx : x ∈ closedBall (0:Plane) 1) (hy : y ∈ closedBall (0:Plane) 1) :
    UniqueShot (exponential Z) (a,x,y) := by
  obtain ⟨flow,E,hF,_,hu,hd⟩ := hs.2.2 x hx
  have hz : Z a x = flow := funext fun v => (hF v).2.1 _ (hf x v)
  have he : exponential Z a x = E := by
    funext v
    unfold exponential
    rw [hz,(hF v).2.2]
  obtain ⟨v,hv,huniq⟩ := hu y hy
  refine ⟨v,?_,?_,?_⟩
  · change exponential Z a x v = y
    rw [he,hv.1]
  · change DifferentiableAt ℝ (exponential Z a x) v ∧ Function.Bijective (fderiv ℝ (exponential Z a x) v)
    rw [he]
    exact hd v hv.2
  · intro w hw
    change exponential Z a x w = y at hw
    rw [he] at hw
    apply huniq w
    refine ⟨hw,geodesic_chord_inside hs.2.1 le_rfl (hF w).1
      (mem_closedBall_zero_iff.mp hx) ?_⟩
    rw [← (hF w).2.2,hw]
    exact mem_closedBall_zero_iff.mp hy

theorem simple_disc_of_local_shots (hs : SimpleFamily S) (hne : S.Nonempty)
    (Z : OrbitFamily (Param S)) (hf : ∀ a x v, solution (media hs a) x v (Z a x v))
    (hc : Continuous (fun p : Endpoints (Param S) × Plane =>
      exponential Z p.1.1 p.1.2.1 p.2))
    (hl : ∀ q ∈ endpointSet (Param S) 1, ∀ v, Shot (exponential Z) q v →
      LocalShot (exponential Z) q v) :
    ∃ b : ℝ, 1 < b ∧ ∀ a, SimpleDisc (media hs a) b := by
  let : CompactSpace (Param S) := isCompact_iff_compactSpace.mp (compact_family hs)
  obtain ⟨B,T,R,hB,_,_,hr⟩ := common_velocity_bound hs hne
  have hnear (q : Endpoints (Param S)) (hq : q ∈ endpointSet (Param S) 1) :
      ∀ᶠ p in 𝓝 q, UniqueShot (exponential Z) p := by
    have hu : UniqueShot (exponential Z) q :=
      unit_disk_shot (media_spec hs q.1).2.1 (hf q.1) hq.2.1 hq.2.2
    refine stable_shot (R:=R) hc hu (hl q hq) ?_
    have hx : ‖q.2.1‖ < B := (mem_closedBall_zero_iff.mp hq.2.1).trans_lt hB
    have hy : ‖q.2.2‖ < B := (mem_closedBall_zero_iff.mp hq.2.2).trans_lt hB
    have hp : ∀ᶠ p : Endpoints (Param S) in 𝓝 q, ‖p.2.1‖ < B ∧ ‖p.2.2‖ < B := by
      exact ((continuous_snd.fst.norm.continuousAt.eventually (gt_mem_nhds hx)).and
        (continuous_snd.snd.norm.continuousAt.eventually (gt_mem_nhds hy)))
    filter_upwards [hp] with p h
    intro w hw
    have hz := hf p.1 p.2.1 w
    have he : ‖(Z p.1 p.2.1 w 1).1‖ ≤ B := by
      change (Z p.1 p.2.1 w 1).1 = p.2.2 at hw
      rw [hw]
      exact h.2.le
    have hin := geodesic_chord_inside (media_spec hs p.1).2.1.2.1 hB.le hz h.1.le he
    have h₀ := (hr _ _ _ _ hz).2 hin 0
    simpa only [hz.1] using h₀
  obtain ⟨r,hr',hsol⟩ := uniform_enlargement hnear
  let b := min r B
  have hb : 1 < b := lt_min hr' hB
  refine ⟨b,hb,?_⟩
  intro a
  have hd := (media_spec hs a).2.1.2.1
  refine ⟨hb.le,hd,?_⟩
  intro x hx
  have hu (y : Plane) (hy : y ∈ closedBall 0 b) :
      UniqueShot (exponential Z) (a,x,y) :=
    hsol (a,x,y) ⟨mem_univ _,closedBall_subset_closedBall (min_le_left _ _) hx,
      closedBall_subset_closedBall (min_le_left _ _) hy⟩
  refine ⟨Z a x,exponential Z a x,?_,?_,?_,?_⟩
  · intro v
    refine ⟨hf a x v,?_,rfl⟩
    intro z hz
    exact phase_uniqueness hd hz.2 (hf a x v).2 (hz.1.trans (hf a x v).1.symm)
  · intro v hv
    obtain ⟨t,ht,he⟩ := (hr _ _ _ _ (hf a x v)).1 hv
    exact ⟨t,ht,(min_le_right r B).trans_lt he⟩
  · intro y hy
    obtain ⟨v,hv,_,uniq⟩ := hu y hy
    refine ⟨v,⟨hv,geodesic_chord_inside hd hb.le (hf a x v)
      (mem_closedBall_zero_iff.mp hx) ?_⟩,fun w hw => uniq w hw.1⟩
    change (Z a x v 1).1 = y at hv
    rw [hv]
    exact mem_closedBall_zero_iff.mp hy
  · intro v hv
    obtain ⟨w,_,hreg,uniq⟩ := hu (exponential Z a x v)
      (mem_closedBall_zero_iff.mpr (hv 1 ⟨zero_le_one,le_rfl⟩))
    have he : v = w := uniq v rfl
    rw [he]
    exact hreg

#print axioms unit_disk_shot
#print axioms simple_disc_of_local_shots
end Helmholtz.Interfaces.RayForms
end
