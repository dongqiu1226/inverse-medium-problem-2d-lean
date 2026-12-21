import NextB1Local

/-! Simultaneous construction on the closed prior. The time scale,
cutoff tube, endpoint transform and mixed derivative are now all fixed
by the original optical ODE. The extra inverse identity is on B_D². -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Prior
open Helmholtz.P1S5Polar (Coeffs)
open scoped Topology Real ContDiff
set_option maxHeartbeats 3100000

variable {S : Set Medium} {hs : SimpleFamily S} {s : Survey} {R : ℝ}

structure RegularPolar (hs : SimpleFamily S) (R : ℝ) : Prop where
  simple : ∀ a, SimpleDisc (media hs a) R
  unfocal : ∀ a, Jets.Unfocal (media hs a) R
  jets : @Jets.PolarJets (Param S) (TopologicalSpace.metrizableSpaceMetric _) (media hs) R

theorem RegularPolar.atlas (h : RegularPolar hs R) (hne : S.Nonempty)
    (hr : s.b < R) (hj : s.j = localJ R)
    (q : ∀ a, PolarInput s (media hs a))
    (hf : ∀ a, BoundaryLaunchFamily s.b (media hs a)) :
    Nonempty (CylinderAtlas s hs) ∧
    (∃ c B, 0 < c ∧ ∀ n ∈ S, ∃ g : Coeffs, g.OnDisk R c B ∧ FullIdentityE s n g) ∧
    (∀ n ∈ S, DiskChangeE s n) := by
  letI : MetricSpace (Param S) := TopologicalSpace.metrizableSpaceMetric _
  letI : CompactSpace (Param S) := isCompact_iff_compactSpace.mp (compact_family hs)
  have hn : ∀ a, ContDiff ℝ 4 (media hs a).n := fun a => (media_spec hs a).2.2.1
  obtain ⟨c,B,hc,hg,hv⟩ := h.jets.constants h.simple hn h.unfocal
  have hR := s.hb.trans hr
  have hb := s.hd.trans s.hb
  have hu := fun a => smooth_disk hs hne a (h.simple a)
  refine ⟨?_,⟨c,B,hc,?_⟩,?_⟩
  · refine assemble hne hR hc _ hg hv q ?_ ?_ ?_ (fun a => arcs s.b (media hs a))
      (fun a => turn s.b (media hs a)) (fun a => rate s.b (media hs a))
      (fun a => (hu a).actual hb hr) (fun a => (hu a).chart hb hr)
      (fun a => lap_rate hs hne a hb hr (h.simple a)) (fun a => (hu a).travel hb hr) hf
    · intro a
      rw [hj]
      exact h.jets.measurableJ h.simple hn h.unfocal a
    · intro a x _ y _ _
      rw [hj]
      exact localJ_symmetric (h.simple a) (hn a) x y
    exact fun a => localJ_optical (h.simple a) (hn a) hR.le (congrFun hj _)
  · intro n hn'
    obtain ⟨a,rfl⟩ := covers hs hn'
    exact ⟨_,hg a,localJ_full (hn a) hR.le (congrFun hj _)⟩
  intro n hn'
  obtain ⟨a,rfl⟩ := covers hs hn'
  exact (q a).change

theorem RegularPolar.bounds (h : RegularPolar hs R) :
    ∃ c C, 0 < c ∧ 0 < C ∧ ∀ n ∈ S, Jets.Comparable n R c C := by
  letI : MetricSpace (Param S) := TopologicalSpace.metrizableSpaceMetric _
  letI : CompactSpace (Param S) := isCompact_iff_compactSpace.mp (compact_family hs)
  obtain ⟨c,C,hc,hC,hu⟩ := h.jets.compare h.simple
    (fun a => (media_spec hs a).2.2.1) h.unfocal
  refine ⟨c,C,hc,hC,?_⟩
  intro n hn
  obtain ⟨a,rfl⟩ := covers hs hn
  exact hu a

#print axioms RegularPolar.atlas
#print axioms RegularPolar.bounds
end Helmholtz.Simple.Upper.Incoming.Boundary
end
