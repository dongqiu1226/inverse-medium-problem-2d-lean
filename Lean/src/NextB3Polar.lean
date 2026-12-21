import NextB3Extend

/-! Recover the previously used PolarBeam interface from raw polar
data. The gradient, both transport identities, and their coincidences
on open charts use the same source and the same angular density. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect.Cone
open Helmholtz.Data (Plane Medium)
open Helmholtz.Paper.WKB
open Helmholtz.Concentration.BTwo (grad)
open Helmholtz.Concentration.BTwo.Ge (NearC)
open Helmholtz.Simple.OpticalWKB (flat)
open MeasureTheory Filter Set Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 1800000

variable {n : Medium} {y z : Plane} {r Z R u θ : ℝ}

namespace Source
variable (p : Source n y r R) (h : Crop y Z R)

theorem polar (hu : (u,θ) ∈ p.region) (hz : ‖p.X u θ‖ < Z) :
    PolarBeam (p.beam h) n y p.X p.T r u θ := by
  have hr := p.start _ hu
  have hi : u ∈ Icc r u := ⟨hr.1.le,le_rfl⟩
  have hh := p.image _ hu
  have hs : p.X u θ ∈ field y r Z := ⟨hh.1,hz⟩
  have hc : ContinuousAt (Function.uncurry p.X) (u,θ) :=
    (p.smooth _ hu _ hi).at_point.continuousAt
  have he : ∀ᶠ q : Coordinates in 𝓝 (u,θ), q ∈ p.region ∧ p.X q.1 q.2 ∈ field y r Z :=
    (show ∀ᶠ q in 𝓝 (u,θ), q ∈ p.region from p.domain_open.mem_nhds hu).and
      (hc.eventually (show ∀ᶠ x in 𝓝 (p.X u θ), x ∈ field y r Z from
        (field_open _ _ _).mem_nhds hs))
  obtain ⟨hf,ha⟩ := p.extension h hh.1
  refine ⟨p.launch,⟨p.small,hr.1.le⟩,hr.2,by linarith [p.small,p.inner],
    p.noFocus _ hu,p.smooth _ hu,p.index _ hu,hf,ha,rfl,?_,?_,?_⟩
  · filter_upwards [he] with q hq
    exact (p.beam_agrees h hq.2).1.trans (p.value (u:=q.1) (θ:=q.2) hq.1).1
  · filter_upwards [he] with q hq
    exact (p.beam_agrees h hq.2).2.1.trans (p.value (u:=q.1) (θ:=q.2) hq.1).2.1
  filter_upwards [he] with q hq
  exact (p.beam_agrees h hq.2).2.2.trans (p.value (u:=q.1) (θ:=q.2) hq.1).2.2

theorem chart (hz : z ∈ field y r Z) :
    ∃ u θ, p.X u θ = z ∧ PolarBeam (p.beam h) n y p.X p.T r u θ := by
  obtain ⟨⟨u,θ⟩,hu,he⟩ := p.onto z ⟨hz.1,hz.2.trans h.outside⟩
  change p.X u θ = z at he
  exact ⟨u,θ,he,p.polar h hu (he.symm ▸ hz.2)⟩

theorem flat_cone (hz : r < ‖z-y‖) (h' : 1+‖z-y‖ < ‖y‖) :
    ∃ θ, p.X ‖z-y‖ θ = z ∧ PolarBeam (p.beam h) n y p.X p.T r ‖z-y‖ θ := by
  obtain ⟨θ,he,hp⟩ := p.cone hz h'
  refine ⟨θ,he,p.polar h hp ?_⟩
  have hh := norm_add_le (z-y) y
  rw [sub_add_cancel] at hh
  rw [he]
  linarith [h.inside]

theorem equations (hz : z ∈ field y r Z) :
    let b := p.beam h
    ‖b.Y z‖^2 = n.n z ∧ transfer b.Y (laplace b.φ z) b.a z = 0 ∧
      transfer b.Y (laplace b.φ z) b.b z = -laplace b.a z := by
  obtain ⟨u,θ,rfl,hp⟩ := p.chart h hz
  exact hp.identities.2

theorem local_beam (hz : z ∈ field y r Z) :
    NearC 4 (p.beam h).φ z ∧ NearC 3 (p.beam h).a z ∧ NearC 1 (p.beam h).b z := by
  obtain ⟨hφ,ha,hb⟩ := p.regular (show z ∈ field y r R from
    ⟨hz.1,hz.2.trans h.outside⟩)
  have hv : ∀ᶠ x in 𝓝 z, x ∈ field y r Z := (field_open _ _ _).mem_nhds hz
  exact ⟨hφ.congr (hv.mono fun x hx => (p.beam_agrees h hx).1),
    ha.congr (hv.mono fun x hx => (p.beam_agrees h hx).2.1),
    hb.congr (hv.mono fun x hx => (p.beam_agrees h hx).2.2)⟩
end Source
#print axioms Source.chart
#print axioms Source.equations
end Helmholtz.Simple.Upper.Defect.Cone
end
