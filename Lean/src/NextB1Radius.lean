import CloseRay
import HourBCylinder

/-! §5, lines 1440–1447. The radius is fixed on the entire closure of
the coefficient family. The no-return lemma is needed for monotonicity
of simplicity; existence on a larger disk by itself does not suffice. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Prior
open scoped Topology Real ContDiff
set_option maxHeartbeats 2000000

variable {S : Set Medium} {hs : SimpleFamily S} {a : Param S}
    {b r R γ : ℝ} {n : Medium}

theorem smaller (h : SimpleDisc n R) (hr : 1 ≤ r) (hb : r ≤ R) :
    SimpleDisc n r := by
  refine ⟨hr,h.2.1,?_⟩
  intro x hx
  obtain ⟨flow,E,hsol,hesc,hend,hder⟩ := h.2.2 x (closedBall_subset_closedBall hb hx)
  refine ⟨flow,E,hsol,?_,?_,?_⟩
  · intro v hv
    obtain ⟨t,ht,hout⟩ := hesc v hv
    exact ⟨t,ht,hb.trans_lt hout⟩
  · intro y hy
    obtain ⟨v,hv,hu⟩ := hend y (closedBall_subset_closedBall hb hy)
    have he : (flow v 1).1 = y := (hsol v).2.2.symm.trans hv.1
    refine ⟨v,⟨hv.1,geodesic_chord_inside h.2.1 hr (hsol v).1
      (mem_closedBall_zero_iff.mp hx) ?_⟩,?_⟩
    · rw [he]
      exact mem_closedBall_zero_iff.mp hy
    intro w hw
    exact hu w ⟨hw.1,fun t ht => (hw.2 t ht).trans hb⟩
  · intro v hv
    exact hder v (fun t ht => (hv t ht).trans hb)

structure Collar (hs : SimpleFamily S) (γ : ℝ) : Prop where
  pos : 0 < γ
  small : γ < 1
  simple : ∀ a : Param S, SimpleDisc (media hs a) (1+4*γ)

theorem collar_exists (hs : SimpleFamily S) (hne : S.Nonempty) :
    ∃ γ, Collar hs γ := by
  obtain ⟨R,hR,h⟩ := OpticalPath.enlarged hs hne
  let ε := min ((R-1)/4) (1/2)
  have he : 0 < ε := lt_min (by linarith) (by norm_num)
  have hle : ε ≤ 1/2 := min_le_right _ _
  have he' : ε ≤ (R-1)/4 := min_le_left _ _
  exact ⟨ε,he,by linarith,fun a => smaller (h a) (by linarith) (by linarith)⟩

theorem Collar.at_radius (h : Collar hs γ) (hr : 1 ≤ r) (hr' : r ≤ 1+4*γ)
    (a : Param S) : SimpleDisc (media hs a) r :=
  smaller (h.simple a) hr hr'

theorem Collar.original (h : Collar hs γ) (hr : 1 ≤ r) (hr' : r ≤ 1+4*γ)
    (hn : n ∈ S) : SimpleDisc n r := by
  obtain ⟨a,rfl⟩ := covers hs hn
  exact h.at_radius hr hr' a

theorem Collar.observation (h : Collar hs γ) (a : Param S) :
    SimpleDisc (media hs a) (1+γ) :=
  h.at_radius (by linarith [h.pos]) (by linarith [h.pos]) a

theorem Collar.trajectories (h : Collar hs γ) :
    OpticalRays (range (media hs)) (1+γ) (actualFlow (1+γ)) (actualExit (1+γ)) :=
  physical_flow (by linarith [h.pos]) (by rintro _ ⟨a,rfl⟩; exact h.observation a)

theorem Collar.common_time (h : Collar hs γ) (hne : S.Nonempty) :
    ∃ T : ℝ, 0 < T ∧ ∀ a : Param S, ∀ q ∈ incomingWindow (1+γ),
      actualExit (1+γ) (media hs a) q ≤ T := by
  obtain ⟨T,hT,h₀⟩ := uniform_escape hs hne (b:=1+γ) h.observation
  refine ⟨T,hT,?_⟩
  intro a q hq
  by_contra! ht
  exact h₀ a _ (flight_resides h.trajectories ⟨a,rfl⟩ hq ht.le)

def Collar.bump (h : Collar hs γ) : ContDiffBump (0:Plane) :=
  ⟨1+2*γ,1+3*γ,by linarith [h.pos],by linarith [h.pos]⟩

theorem Collar.sizes (h : Collar hs γ) :
    1 < 1+γ/2 ∧ 1+γ/2 < 1+γ ∧
    1+γ < (1+3*γ/2) ∧ 1+3*γ/2 < h.bump.rIn ∧
    h.bump.rOut < 1+4*γ ∧ 1+4*γ < 7 := by
  change _ ∧ _ ∧ _ ∧ 1+3*γ/2 < 1+2*γ ∧ 1+3*γ < 1+4*γ ∧ _
  exact ⟨by linarith [h.pos],by linarith [h.pos],by linarith [h.pos],
    by linarith [h.pos],by linarith [h.pos],by linarith [h.small]⟩

theorem Collar.gap (h : Collar hs γ) {x y : Plane}
    (hx : ‖x‖ ≤ 1+γ/2) (hy : ‖y‖ = 1+γ) : γ/2 ≤ ‖x-y‖ := by
  rw [norm_sub_rev]
  exact (show γ/2 ≤ ‖y‖-‖x‖ by linarith).trans (norm_sub_norm_le y x)

theorem Collar.shell (h : Collar hs γ) {z : Plane} (hz : h.bump.rIn ≤ ‖z‖)
    (ht : 0 < r) (hr : 2*r < γ/2) :
    max (1+3*γ/2) (1+γ+2*r) < ‖z‖ := by
  change 1+2*γ ≤ ‖z‖ at hz
  exact max_lt (by linarith [h.pos]) (by linarith [h.pos])

#print axioms collar_exists
#print axioms Collar.common_time
end Helmholtz.Simple.Upper.Incoming.Boundary
end
