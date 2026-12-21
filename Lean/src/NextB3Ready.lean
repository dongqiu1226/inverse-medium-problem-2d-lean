import NextB3Atlas
import NextB3Edges
import NextB1Ready

/-! The instrument is fixed by the same collar and the same geodesic
family as the inverse. The remaining estimates are on derivatives of
the raw fields, before the cutoff, angle substitution, stationary
phase argument and convolution at the frequency dependent scale. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Data (Plane Medium)
open Helmholtz.Interfaces (SimpleFamily)
open Helmholtz.Interfaces.RayForms (BoundaryLaunchFamily)
open Helmholtz.P1S5Prior (Param media covers)
open Helmholtz.Paper.Stationary Helmholtz.Paper.Stationary.Polar
open Helmholtz.Radial (Profile Relations)
open Adaptive Defect Defect.Cone
open MeasureTheory Filter Set Metric
open scoped Topology Real ContDiff
set_option maxHeartbeats 4300000
set_option synthInstance.maxSize 512

variable {s : Survey} {S : Set Medium} {hs : SimpleFamily S}
  {γ H J B A c C : ℝ} {P : Profile} {l : ℕ} {β : ℝ} {o : Observation}

structure OpticalJets (d : Collar hs γ) (hb : s.b = 1+γ) (H J B A : ℝ) : Prop where
  positive : 0 < H
  bound : 0 ≤ A
  smooth : ∀ n ∈ S, ContDiff ℝ 5 n.n
  mixed : ∀ n ∈ S, Mixed (s.model n) (1+3*γ/4) H
  components : ∀ n ∈ S, InitialJets (s.model n) (1+3*γ/4) H
  joint : JointSlab (fun a => s.model (media hs a)) s.D (arclength s.b)
  correction : ∀ n ∈ S, Measurable (Function.uncurry (s.correct n))
  circle : ∀ n ∈ S, ∀ x ∈ ball (0:Plane) s.D,
    Controlled 3 J ((s.model n).fromBoundary x) ∧ Controlled 1 B (s.correct n x)
  polar : ∀ n, ∀ hn : n ∈ S, ∀ t,
    RawBounds (chosen d hb hn (smooth n hn) t) (standard d hb).Z A

theorem OpticalJets.wave {d : Collar hs γ} {hb : s.b = 1+γ}
    (h : OpticalJets d hb H J B A) (hne : S.Nonempty)
    (hd : s.D = 1+γ/2) (hp : Physical s (1+3*γ)) (he : s.correct = emitted s.b γ)
    (p : RegularPolar hs (1+3*γ))
    (hgeo : ∀ a, Geodesics s (media hs a) (aim s.b (media hs a)) (1+3*γ/4))
    (hc : 0 < c) (hC : 0 < C) (hj : ∀ n ∈ S, Jets.Comparable n (1+3*γ) c C)
    (ha : edgeCost s H J B c ≤ s.A)
    (cy : CylinderAtlas s hs) : Nonempty (WaveGeometry (standard d hb) hs) := by
  have hu := fun a => smooth_disk hs hne a (p.simple a)
  have hh : Adaptive.Lens s hs (1+3*γ) (1+3*γ/4) H :=
    ⟨fun a => aim s.b (media hs a),hgeo,hp.radius,by linarith [d.pos],h.positive,hu,
      h.mixed,h.components,h.joint⟩
  obtain ⟨m,W,⟨family⟩⟩ := hh.family hne
  refine ⟨⟨1+3*γ/4,H,m,W,A,c,C,h.bound,hC,family,?_,?_,?_,?_,?_⟩⟩
  · intro n hn
    exact Cone.record d hb hn (h.smooth n hn) (congrFun hp.jacobi n) (congrFun he n)
      (hj n hn) (h.polar n hn)
  · intro n hn
    obtain ⟨a,rfl⟩ := covers hs hn
    exact edge_regular hp (hu a) (hgeo a) (h.mixed _ hn) hc (hj _ hn)
      (cy.record a).measurable (h.correction _ hn) (h.circle _ hn) ha
  · intro n hn e
    obtain ⟨a,rfl⟩ := covers hs hn
    rw [hp.ends]
    exact (hu a).endpoint_meas (s.hd.trans s.hb) hp.radius
      ((hu a).entry_measurable (s.hd.trans s.hb) hp.radius
        (continuous_interior_map hs hne a false)).1 e
  · intro n _ x _
    exact ⟨by rw [he]; exact emitted_periodic s γ n x,hp.periodic_cosine n x⟩
  intro n hn
  obtain ⟨a,rfl⟩ := covers hs hn
  exact hp.orientation (cy.simple a)

theorem OpticalJets.atlas {d : Collar hs γ} {hb : s.b = 1+γ}
    (h : OpticalJets d hb H J B A) (hne : S.Nonempty)
    (hd : s.D = 1+γ/2) (hp : Physical s (1+3*γ)) (he : s.correct = emitted s.b γ)
    (p : RegularPolar hs (1+3*γ))
    (hgeo : ∀ a, Geodesics s (media hs a) (aim s.b (media hs a)) (1+3*γ/4))
    (hc : 0 < c) (hC : 0 < C) (hj : ∀ n ∈ S, Jets.Comparable n (1+3*γ) c C)
    (ha : edgeCost s H J B c ≤ s.A)
    (hw : PolarJacobiFormula) (hl : SantaloIdentity)
    (hf : ∀ a, BoundaryLaunchFamily s.b (media hs a))
    (laws : OpticalLaws P) (hr : Relations P)
    (times : GeometricTimes s o S ((l:ℝ)+β)) (inv : InverseAtlasE s S l) :
    OpticalAtlas P S l β := by
  have hfan := p.fan hw hl hne hp.toAligned
  obtain ⟨⟨cy⟩,_⟩ := p.atlas hne hp.radius hp.jacobi hfan hf
  obtain ⟨wave⟩ := h.wave hne hd hp he p hgeo hc hC hj ha cy
  exact wave.atlas laws hr cy times inv

#print axioms OpticalJets.wave
#print axioms OpticalJets.atlas
end Helmholtz.Simple.Upper.Incoming.Boundary
end
