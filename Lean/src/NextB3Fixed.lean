import NextB3Ready

/-! Close the choice of all scalar parameters in the instrument.
The differentiable estimates are posed on the radius and fields
alone. Their statement uses unit bookkeeping constants. The actual
bounds on the fitted survey are selected after those estimates. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Data (Plane Medium)
open Helmholtz.Interfaces (SimpleFamily)
open Helmholtz.Interfaces.RayForms (BoundaryLaunchFamily)
open Helmholtz.P1S5Prior (Param media)
open Helmholtz.Radial (Profile Relations)
open Helmholtz.Paper.Stationary.Polar (arclength)
open Adaptive Defect Defect.Cone
open MeasureTheory Filter Set Metric
open scoped Topology Real ContDiff
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 512

variable {S : Set Medium} {hs : SimpleFamily S}
  {γ H J B A c : ℝ} {P : Profile} {l : ℕ} {β : ℝ} {d : Collar hs γ}

def reference (d : Collar hs γ) := instrument γ 1 1 d.pos one_pos

def JetBounds (d : Collar hs γ) :=
  ∃ H J B A, OpticalJets (s:=reference d) d rfl H J B A

theorem transfer_jets (h : OpticalJets (s:=reference d) d rfl H J B A)
    (hc : 0 < c) (T : ℝ) :
    OpticalJets (s:=instrument γ c T d.pos hc) d rfl H J B A :=
  ⟨h.positive,h.bound,h.smooth,h.mixed,h.components,h.joint,h.correction,h.circle,h.polar⟩

theorem JetBounds.choose (h : JetBounds d) (hne : S.Nonempty)
    (p : RegularPolar hs (1+3*γ)) (hn : NormalVariationFormula)
    (hw : PolarJacobiFormula) (hl : SantaloIdentity)
    (hf : ∀ a, BoundaryLaunchFamily (1+γ) (media hs a)) :
    ∃ (c T : ℝ) (hc : 0 < c), let s := instrument γ c T d.pos hc;
      Nonempty (CylinderAtlas s hs) ∧ Nonempty (WaveGeometry
        (standard (s:=s) d rfl) hs) := by
  obtain ⟨H,J,B,A,hj⟩ := h
  obtain ⟨c,_,hc,_,hg⟩ := p.choose d.pos hn hne
  obtain ⟨m,C,hm,hC,hb⟩ := p.bounds
  let T := edgeCost (instrument γ c 1 d.pos hc) H J B m
  let s := instrument γ c T d.pos hc
  have hp : Physical s (1+3*γ) := survey_physical _ _ _ _ _ _ _ _
  obtain ⟨⟨cy⟩,_⟩ := p.atlas hne hp.radius hp.jacobi
    (p.fan hw hl hne hp.toAligned) hf
  refine ⟨c,T,hc,⟨cy⟩,?_⟩
  exact (transfer_jets hj hc T).wave hne rfl hp rfl p
    (fun a => (hg T a).1) hm hC hb le_rfl cy

theorem JetBounds.optical (h : JetBounds d) (hne : S.Nonempty)
    (p : RegularPolar hs (1+3*γ)) (hn : NormalVariationFormula)
    (hw : PolarJacobiFormula) (hl : SantaloIdentity)
    (hf : ∀ a, BoundaryLaunchFamily (1+γ) (media hs a))
    (laws : OpticalLaws P) (hr : Relations P)
    (times : ∀ (c T : ℝ) (hc : 0 < c), ∃ o,
      GeometricTimes (instrument γ c T d.pos hc) o S ((l:ℝ)+β))
    (inv : ∀ (c T : ℝ) (hc : 0 < c), InverseAtlasE (instrument γ c T d.pos hc) S l) :
    OpticalAtlas P S l β := by
  obtain ⟨c,T,hc,⟨cy⟩,⟨g⟩⟩ := h.choose hne p hn hw hl hf
  obtain ⟨_,ht⟩ := times c T hc
  exact g.atlas laws hr cy ht (inv c T hc)

#print axioms JetBounds.choose
#print axioms JetBounds.optical
end Helmholtz.Simple.Upper.Incoming.Boundary
end
