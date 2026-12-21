import ClockFromNative
import FinishB3High
import TerminalLower

noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Metric
open Helmholtz.Data (Medium)
open Helmholtz.HourD (ClassicalFacts)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.Diff.Smoothing (SmoothBound)
open Helmholtz.Paper.WKB
open Helmholtz.Concentration.Shortening.Rounding.Coarse (LinearPeano)
open Helmholtz.Simple.Upper.Uniform (high_remainders)
open Defect Defect.Cone
open scoped Real ContDiff
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {S : Set Medium} {hs : SimpleFamily S} {H : Radial.Profile}
    {γ A β ε : ℝ} {l : ℕ}

theorem expansion54_of_optics (d : Collar hs γ) (hne : S.Nonempty)
    (hf : SmoothBound S A) (hp : LinearPeano) (hj : JacobiSignFormula)
    (hw : PolarJacobiFormula) (hl : SantaloIdentity) (hn : NormalVariationFormula)
    (hD : DiskFacts) (c : ClassicalFacts H) (h₂ : TwoOrders H) (hg : Helmholtz.HourD.Geometry S)
    (hr : S ⊆ Diff.regular l β ε) (hb : 0 < β) (hu : β ≤ 1) (hm : 5 ≤ (l:ℝ)+β) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ o : Observation, o.green = chosenGreenE c h₂ ∧
      Expansion54 (reference d) S ((l:ℝ)+β) o K := by
  obtain ⟨q,K,C,B,hK,_,_,hrem⟩ := high_remainders d hne hf hp hj hn hw hl c h₂ hg
    (Shell.symbol_of_two_orders_b8 c.relations h₂) hD
  exact ⟨K,hK,expansion54_from_bound d hne hf c h₂ hg hr hb hu hm q K C B hrem⟩

#print axioms expansion54_of_optics
end Helmholtz.Simple.Upper.Incoming.Boundary
end
