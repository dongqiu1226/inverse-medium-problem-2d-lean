import TerminalLower
import TwoOrdersFromProfile
import ExteriorRate
import TraceMain
noncomputable section
namespace Helmholtz.Simple.Diff.LowerAudit
open Helmholtz.Data Helmholtz.P1S5Flow
open Helmholtz.HourD (ClassicalFacts)
open Helmholtz.HourD.B8Native (PoissonRegularity fixed_from_poisson)
open Helmholtz.Instability.P1HS.Cone.Source (ExteriorExpansion)
open Helmholtz.Interfaces (SimpleFamily)
open Helmholtz.Concentration.Shortening.Rounding.Coarse.Peano (linearPeano)
open Helmholtz.Paper.WKB (TwoOrders)
open Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Simple.Upper.Defect.Cone (DiskFacts)
open Set MeasureTheory Filter
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 2048

theorem lower_physics {H : Radial.Profile} (c : ClassicalFacts H)
    (p : PoissonRegularity) (profile : ∃ F, Helmholtz.Paper.Window.HankelProfile 1 (H 0) F)
    (hj : JacobiSignFormula) (hn : NormalVariationFormula) (hw : PolarJacobiFormula)
    (hl : SantaloIdentity) (trace : Helmholtz.Nontrapping.ShellGain.Arc.Flat.MultiplicativeTrace) :
    ∃ η : ℝ, 0 < η ∧ ∀ (l : ℕ) (β ε : ℝ), 0 < β → β ≤ 1 →
      5 ≤ (l:ℝ)+β → 0 < ε → ε ≤ η →
      SimpleFamily (smallClass l β ε) ∧
      (∃ F : Forward, Acoustic.ForwardProblem (smallClass l β ε) F) ∧
      ∀ D b : ℝ, 0 < D → 0 < b → LowerRates l β ε D b :=
  by
    obtain ⟨F,hF⟩ := profile
    exact theorem_1_2_lower c p (Helmholtz.HourD.Exterior.exterior c ⟨F,hF⟩)
      (Helmholtz.Main.HankelJets.two_orders c.relations c.hankel hF) hj hn hw hl
      (Helmholtz.Nontrapping.ShellGain.Arc.Flat.disk_facts c.poisson trace)

#print axioms lower_physics
#print axioms theorem_1_2_lower
end Helmholtz.Simple.Diff.LowerAudit
end

