
import TwoOrdersFromProfile
import PeanoGlobal
import TerminalLower
import TraceMain

import ClockHigh
import NativeCombined
import Physical51

noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set
open Helmholtz.Data (Medium Forward)
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.HourD (ClassicalFacts BesselNormalization geometry_simple51)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.Diff.Smoothing (SmoothBound)
open Helmholtz.Paper.WKB
open Helmholtz.Concentration.Shortening.Rounding.Evolution
open Helmholtz.Simple.Diff.Regularization (FixedIncident)
open Helmholtz.Instability.P1HS.Cone.Source (ExteriorExpansion)
open Helmholtz.Optimality.AngularParity.Disk.Wide (physical51 PhysicalSynthesis)
open Helmholtz.Concentration.Shortening.Rounding.Coarse (LinearPeano)
open Defect Defect.Cone
open scoped Real ContDiff
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

/-- Use the collar supplied by the caller. In particular no equality of radii
chosen independently in the phase estimate and the ray estimate is assumed. -/
theorem clipping_at_collar {H : Radial.Profile} (c : ClassicalFacts H)
    (hj : BesselNormalization H) (ht : TwoOrders H)
    (shortening : SurfaceTheorem) (tube : SignedCollar)
    (d : FixedIncident) (ex : ExteriorExpansion)
    (hp : LinearPeano) (sign : JacobiSignFormula) (polar : PolarJacobiFormula)
    (san : SantaloIdentity) (hn : NormalVariationFormula) (hD : DiskFacts) :
    ∃ F : Forward, ∀ S : Set Medium, ∀ hs : SimpleFamily S, S.Nonempty →
      ForwardProblem S F ∧ ∀ γ : ℝ, ∀ D : Collar hs γ,
      ∀ A : ℝ, SmoothBound S A → ∀ (l : ℕ) (β ε : ℝ),
      S ⊆ Diff.regular l β ε → 0 < β → β ≤ 1 → 5 ≤ (l:ℝ)+β →
      ∀ G : Forward, ForwardProblem S G →
      (∃ o : Observation, o.green = chosenGreenE c ht ∧
        PhysicalSynthesis (reference D) o S G) ∧
      NativeClippingAt (reference D) S G ((l:ℝ)+β) ∧ NativeClipping S G ((l:ℝ)+β) := by
  obtain ⟨F,hF⟩ := physical51 c hj ht shortening tube d ex
  refine ⟨F,?_⟩
  intro S hs hne
  obtain ⟨hf,hw⟩ := hF S hs
  refine ⟨hf,?_⟩
  intro γ D
  intro A hA l β ε hr hb hu hm G hG
  obtain ⟨q,hq,hsynth,_⟩ := hw G hG
  obtain ⟨K,hK,o,ho,hwidth,he,hreg,htrace⟩ := expansion54_of_optics D hne hA hp sign polar san
    hn hD c ht (geometry_simple51 shortening tube hs) hr hb hu hm
  have hρ : o.ρ ≤ γ := by change o.ρ ≤ 1+γ-1 at hwidth; linarith
  have hclip := clip_of_expansion D (s:=reference D) rfl san (hsynth _) (ho.trans hq.symm)
    hρ hm he hreg htrace
  refine ⟨⟨q,hq,hsynth _⟩,hclip,?_⟩
  obtain ⟨C,hC,hb'⟩ := hclip
  exact ⟨(reference D).b,C,(reference D).hd.trans (reference D).hb,hC,hb'⟩

#print axioms clipping_at_collar
end Helmholtz.Simple.Upper.Incoming.Boundary
end


noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set
open Helmholtz.Data (Medium Forward)
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.HourD (ClassicalFacts BesselNormalization)
open Helmholtz.HourD.B8Native (PoissonRegularity fixed_from_poisson)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.Diff.Smoothing (SmoothBound)
open Helmholtz.Concentration.Shortening.Rounding.Evolution
open Helmholtz.Concentration.Shortening.Rounding.Coarse.Peano (linearPeano)
open Helmholtz.Instability.P1HS.Cone.Source (ExteriorExpansion)
open Helmholtz.Optimality.AngularParity.Disk.Wide (PhysicalSynthesis)
open Helmholtz.Paper.Window (HankelProfile)
open Helmholtz.Nontrapping.ShellGain.Arc.Flat (MultiplicativeTrace disk_facts)
open Helmholtz.Direct.Comparison (PoissonInteriorL2)
open Helmholtz.Main.HankelJets (two_orders)
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

theorem clipping_from_physics {H : Radial.Profile} (c : ClassicalFacts H)
    (hj : BesselNormalization H) (a : ∃ F, HankelProfile 1 (H 0) F)
    (shortening : SurfaceTheorem) (tube : SignedCollar)
    (p : PoissonRegularity) (ex : ExteriorExpansion)
    (sign : JacobiSignFormula) (polar : PolarJacobiFormula)
    (san : SantaloIdentity) (hn : NormalVariationFormula)
    (trace : MultiplicativeTrace) :
    ∃ F : Forward, ∀ S : Set Medium, ∀ hs : SimpleFamily S, S.Nonempty →
      ForwardProblem S F ∧ ∀ γ : ℝ, ∀ D : Collar hs γ,
      ∀ A : ℝ, SmoothBound S A → ∀ (l : ℕ) (β ε : ℝ),
      S ⊆ Diff.regular l β ε → 0 < β → β ≤ 1 → 5 ≤ (l:ℝ)+β →
      ∀ G : Forward, ForwardProblem S G →
      (∃ o : Observation, o.green = chosenGreenE c (Helmholtz.Main.HankelJets.two_orders c.relations c.hankel (Classical.choose_spec a)) ∧
        PhysicalSynthesis (reference D) o S G) ∧
      NativeClippingAt (reference D) S G ((l:ℝ)+β) ∧ NativeClipping S G ((l:ℝ)+β) :=
  clipping_at_collar c hj (Helmholtz.Main.HankelJets.two_orders c.relations c.hankel (Classical.choose_spec a)) shortening tube
    (fixed_from_poisson c p) ex linearPeano sign polar san hn (disk_facts c.poisson trace)

theorem physical_seven {H : Radial.Profile} (c : ClassicalFacts H)
    (hj : BesselNormalization H) (a : ∃ F, HankelProfile 1 (H 0) F)
    (shortening : SurfaceTheorem) (tube : SignedCollar)
    (p : PoissonRegularity) (ex : ExteriorExpansion)
    (sign : JacobiSignFormula) (polar : PolarJacobiFormula)
    (san : SantaloIdentity) (hn : NormalVariationFormula)
    (trace : MultiplicativeTrace) :
    ∃ F : Forward, ∀ S : Set Medium, ∀ hs : SimpleFamily S,
      ForwardProblem S F ∧ (S.Nonempty → ∀ γ : ℝ, ∀ D : Collar hs γ,
      ∀ A : ℝ, SmoothBound S A → ∀ (l : ℕ) (β ε : ℝ),
      S ⊆ Diff.regular l β ε → 0 < β → β ≤ 1 → 5 ≤ (l:ℝ)+β →
      ∃ s : Survey, ∃ o : Observation,
        o.green = chosenGreenE c (Helmholtz.Main.HankelJets.two_orders c.relations c.hankel
          (Classical.choose_spec a)) ∧
        ∀ G : Forward, ForwardProblem S G → GeometricSurvey D s o G ((l:ℝ)+β)) := by
  obtain ⟨F,hF⟩ := Helmholtz.Optimality.AngularParity.Disk.Wide.physical51 c hj
    (Helmholtz.Main.HankelJets.two_orders c.relations c.hankel (Classical.choose_spec a))
    shortening tube (fixed_from_poisson c p) ex
  refine ⟨F,?_⟩
  intro S hs
  refine ⟨(hF S hs).1,?_⟩
  intro hne γ D A hf l β ε hr hb hu hm
  exact native_seven D hne hf sign polar san hn c hj a trace
    (Helmholtz.HourD.geometry_simple51 shortening tube hs) hr hb hu hm

#print axioms physical_seven

#print axioms clipping_from_physics
end Helmholtz.Simple.Upper.Incoming.Boundary
end





