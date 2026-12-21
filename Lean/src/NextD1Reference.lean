import NextD1Approx

/-! The family of metrics is fixed before any survey parameters.
The scalar thresholds do not change endpoints or measured times. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Data (Medium)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Prior
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Set
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 512

variable {S : Set Medium} {hs : SimpleFamily S} {γ m : ℝ}

theorem JetBounds.raw (d : Collar hs γ) (edges : JetBounds d)
    (jets : @Jets.PolarJets (Param S) (TopologicalSpace.metrizableSpaceMetric _)
      (media hs) (1+3*γ))
    (launch : ∀ a, BoundaryLaunchFamily (1+γ) (media hs a))
    (o : Observation) (ho : m = order o.degree o.β)
    (reg : ∀ n ∈ S, PhaseLift.Regular (regularTime (reference d) n) o.M)
    (top : ∀ n ∈ S, HolderTop (regularTime (reference d) n) (o.degree+1) o.β o.H)
    (frame : ∀ (c L : ℝ) (hc : 0 < c), ∃ A B M δ : ℝ, 0 < A ∧ 0 ≤ B ∧ 0 < δ ∧
      ∀ a ∈ S, ∀ u : SmoothDisk a (1+3*γ),
        HalfOrder.Variation.Frame (instrument γ c L d.pos hc) S a A B M (1+3*γ) δ
          (by change 1+γ < 1+3*γ; linarith [d.pos]) u) :
    Nonempty (RawGeometry S m) := by
  obtain ⟨H,J,B,A,h⟩ := edges
  refine ⟨⟨hs,γ,d,jets,launch,?_,o,ho,fun _ _ _ => reg,fun _ _ _ => top,?_⟩⟩
  · intro c hc
    exact ⟨H,J,B,A,transfer_jets h hc⟩
  intro c L hc
  exact frame c L hc

#print axioms JetBounds.raw
end Helmholtz.Simple.Upper.Incoming.Boundary
end
