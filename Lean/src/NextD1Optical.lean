import NextB1Atlas
import NextB2Atlas
import NextB3Atlas
import HourELaunched

/-! §5. Choose the phase patch before invoking the half-order
inequality. The launch geometry and the endpoint representatives do
not depend on that choice. The same Jacobian is used on both disks. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms Helmholtz.P1S5Prior
open Helmholtz.P1S5Polar (Coeffs)
open Helmholtz.Radial (Profile Relations)
open MeasureTheory Filter Set
open Boundary HalfOrder Defect Defect.Cone
set_option maxHeartbeats 3600000

variable {S : Set Medium} {hs : SimpleFamily S} {s : Survey} {R : ℝ}
    {H : Profile} {l : ℕ} {β : ℝ} {g : Layout s} {o : Observation}

def Variations (s : Survey) (S : Set Medium) :=
  ∃ A L H G δ : ℝ, ∃ hA : 0 < A, 0 < δ ∧
    ∀ a ∈ S, ∃ e : EndpointE s A, ∃ k : Coefficients,
      Motion s a e k ∧ (∀ j i, Amplitude (k j i) L) ∧
      (∀ᵐ q ∂incomingMeasure s.b, ChordE (rayE s a q) (actualExit s.b a q) H) ∧
      ∀ C ≥ G, ∀ hAC : A ≤ C, FamilyE s S a C C δ (raiseEndpoint e hA.le hAC)

theorem Variations.repatch (h : Variations s S) {t : ℝ} (ht : 0 < t) :
    Variations (s.withPatch t ht) S := by
  obtain ⟨A,L,H,G,δ,hA,hδ,h⟩ := h
  refine ⟨A,L,H,G,δ,hA,hδ,?_⟩
  intro a ha
  obtain ⟨e,k,h₁,h₂,h₃,h₄⟩ := h a ha
  exact ⟨e.repatch ht,k,h₁,h₂,h₃,fun C hC hu => (h₄ C hC hu).repatch ht⟩

theorem WaveGeometry.inverse (h : WaveGeometry g hs) (laws : OpticalLaws H)
    (cy : CylinderAtlas s hs) (hne : S.Nonempty) (hr : s.b < R)
    (hg : ∃ c B, 0 < c ∧ ∀ n ∈ S, ∃ g : Coeffs, g.OnDisk R c B ∧ FullIdentityE s n g)
    (hp : ∀ n ∈ S, Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s n) (hv : Variations s S) : InverseAtlasE s S l := by
  obtain ⟨δ,hδ,hp'⟩ := h.phase.stationary cy laws.fresnel h.edges h.measurable h.periodic h.order
  have valid := hp'.valid (cy.repatch hδ)
  obtain ⟨A,L,D,G,t,hA,ht,hv'⟩ := hv.repatch hδ
  obtain ⟨c,B,hc,hg⟩ := hg
  have polar (n : Medium) (hn : n ∈ S) : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput (s.withPatch δ hδ) n :=
    ⟨(hp n hn).flow,(hp n hn).finite,(hp n hn).time,(hp n hn).coordinates⟩
  have hf : ∀ n ∈ S, ∃ g : Coeffs, g.OnDisk R c B ∧ FullIdentityE (s.withPatch δ hδ) n g := hg
  have inv := inverse_atlas (l:=l) valid hs hne (s.hb.trans hr).le hc hf polar hA ht hv'
  exact inv.repatch s.hδ

theorem WaveGeometry.measured (h : WaveGeometry g hs) (laws : OpticalLaws H)
    (rel : Relations H) (hne : S.Nonempty) (hr : s.b < R)
    (hj : s.j = localJ R) (p : RegularPolar hs R)
    (q : ∀ a, Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s (media hs a))
    (hf : ∀ a, BoundaryLaunchFamily s.b (media hs a))
    (hv : Variations s S) (times : GeometricTimes s o S ((l:ℝ)+β)) :
    OpticalAtlas H S l β := by
  obtain ⟨⟨cy⟩,hg,_⟩ := p.atlas hne hr hj q hf
  have hp (n : Medium) (hn : n ∈ S) : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s n := by
    obtain ⟨a,rfl⟩ := covers hs hn
    exact q a
  exact h.atlas laws rel cy times (h.inverse laws cy hne hr hg hp hv)

#print axioms WaveGeometry.measured
end Helmholtz.Simple.Upper.Incoming
end
