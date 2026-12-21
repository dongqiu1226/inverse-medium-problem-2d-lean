import NextA1Flights

/-! Large masked values give genuine trajectory witnesses. The row
bounds and the phase constraints are extracted from the same sample. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early

open Set Filter Topology MeasureTheory
open Helmholtz.P1Path Helmholtz.P1S4Actual Helmholtz.P1S4Moving
open Helmholtz.P1S4Reference Helmholtz.P1S4RawProp Helmholtz.P1S4Mask
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (Motion)

variable {m : ℝ → Plane → ℝ} {r T h t U G : ℝ} {Ω : Set Plane}
variable (L : RayLeg m r)

structure RayLeg.Sample (Ω : Set Plane) (h t U G : ℝ) : Prop where
  row : ∀ x, Data Ω U (side L.W h t x)
  raw : Raw Ω U (hub L.W h t)
  spatial : ∀ x y, L.W h t (y,x) ≠ 0 → dist L.stop.1 y ≤ r ∧ dist L.start.1 x ≤ r
  follows : ∀ x y, G < ‖L.W h t (y,x)‖ → L.hits h t

theorem RayLeg.samples (cal : Calculus) (M : Motion m) (hT : 0 ≤ T) (hr : 0 < r)
    (hΩ : ∀ u, dist L.start.1 u ≤ r ∨ dist L.stop.1 u ≤ r → u ∈ Ω) :
    Ready (fun h U G => ∀ t, |t| ≤ T → L.Sample Ω h t U G) := by
  have hp := pair_data m T L.energy L.out L.incoming L.beginNear L.endNear
  obtain ⟨C,_,hc,_,h₁⟩ := hp.polynomial
  refine ⟨C,hc,?_⟩
  intro N
  obtain ⟨D,hd,h₂⟩ := L.track cal M hT hr N
  refine ⟨D,hd,?_⟩
  filter_upwards [hp.actual,h₁,h₂] with h h₃ h₄ h₅ U G hu hg t ht
  obtain ⟨hb,_,hs⟩ := h₄ t ht
  have hm : Continuous (L.W h t) := (h₃ t ht).1
  refine ⟨?_,?_,fun x y => hs y x, fun x y hh => h₅ t ht (y,x) (hg.trans_lt hh)⟩
  · intro x
    refine ⟨?_,?_,?_⟩
    · exact (show Continuous (side L.W h t x) by unfold side; fun_prop).measurable
    · intro u hu'
      have he : L.W h t (u,x) = 0 := by
        by_contra hn
        exact hu' (hΩ u (.inr (hs u x hn).1))
      simp [side,he]
    · intro u
      simpa [side] using! (hb (u,x)).trans hu
  · refine ⟨?_,?_,?_⟩
    · exact (show Continuous (fun a : Plane × Plane => hub L.W h t a.1 a.2)
        by unfold hub; fun_prop).measurable
    · intro u v hnot
      have he : L.W h t (v,u) = 0 := by
        by_contra hn
        exact hnot ⟨hΩ u (.inl (hs v u hn).2),hΩ v (.inr (hs v u hn).1)⟩
      simp [hub,he]
    · intro u v
      simpa [hub] using! (hb (v,u)).trans hu

variable {L}

theorem RayLeg.Sample.outer (H : L.Sample Ω h t U G)
    {a : Func} (ha : Gate h (2*r) r U G L.stop a)
    (hk : IsCompact Ω) (hu : 1 ≤ U) (ho : volume.real Ω ≤ U) (hg : 0 ≤ G)
    (x z : Plane) (ht : U^4*G < ‖input a (side L.W h t x) z‖) :
    dist L.stop.1 z ≤ 2*r ∧ L.hits h t := by
  obtain ⟨u,_,h₁,h₂⟩ := ha.filtered.sample (H.row x) hk hu ho hg z ht
  have hlarge : G < ‖L.W h t (u,x)‖ := by simpa [side] using h₂
  have hs := (H.spatial x u (norm_pos_iff.mp (hg.trans_lt hlarge))).1
  exact ⟨(dist_triangle _ u _).trans (by linarith only [hs,ha.near _ _ h₁]),
    H.follows _ _ hlarge⟩

theorem RayLeg.Sample.center (H : L.Sample Ω h t U G)
    {a b : Func} (ha : Gate h (2*r) r U G L.start a) (hb : Gate h (2*r) r U G L.stop b)
    (hk : IsCompact Ω) (hu : 1 ≤ U) (ho : volume.real Ω ≤ U) (hg : 0 ≤ G)
    (z y : Plane) (ht : U^4*G < ‖middle a b (hub L.W h t) z y‖) :
    dist L.start.1 z ≤ 2*r ∧ dist L.stop.1 y ≤ 2*r ∧ L.hits h t := by
  obtain ⟨u,_,v,_,h₁,h₂,h₃⟩ := H.raw.sample ha.filtered hb.filtered hk hu ho hg z y ht
  have hlarge : G < ‖L.W h t (v,u)‖ := by simpa [hub] using h₃
  obtain ⟨hs',hs⟩ := H.spatial u v (norm_pos_iff.mp (hg.trans_lt hlarge))
  have h₄ := ha.near _ _ h₁
  rw [dist_comm] at h₄
  exact ⟨(dist_triangle _ u _).trans (by linarith only [hs,h₄]),
    (dist_triangle _ v _).trans (by linarith only [hs',hb.near _ _ h₂]),
    H.follows _ _ hlarge⟩

end Helmholtz.Nontrapping.ShellGain.Early
end
