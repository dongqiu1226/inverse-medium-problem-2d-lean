import HourDReturn
import HourFTerminalSpeed
import HourFTerminalRapid

noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap FourierTransform
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.Terminal
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
open Helmholtz.P1S4Actual (Pure fixedOp lift)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.P1S4Local (cutoff truncate cutoff_one cutoff_zero cutoff_mult)
open Helmholtz.Interfaces (Pair Smoothing LimitUniqueness Trajectory)
open Helmholtz.ShortSymbol (Symbol)


open Helmholtz.P1S4Exterior (SymbolRules)
open Helmholtz.Paper.Window (coneSymbol)

variable {m : ℝ → Plane → ℝ} {Ψ : ℝ → ℝ → Pair → Pair} {χ : ℝ → ℝ}
    {S T₀ T r R : ℝ} {K : Set Pair}

/-- The real symbol used in the free packet estimate is the product
of a cone plateau and a single window furnished by the moving
exterior cutoffs. It works at every order, uniformly in time. -/
theorem physical (hc : SymbolRules) (law : CosineLaw) (hm : Smoothing m)
    (hu : LimitUniqueness m)
    (hf : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z))
    (H : Profile χ) (hs : 0 < S) (h₀ : 0 ≤ T₀) (hT : 0 ≤ T) (hk : IsCompact K)
    (harr : Arrival m Ψ χ S T₀ T K) (hout : K ⊆ outgoingSet r R) :
    ∃ (ψ : Symbol) (W : Op), Pure ψ ∧ coneSymbol r R 1 (coneLift ψ) ∧
      spatial (decayWeight 1) W ∧ terminalRapid m χ ψ W S T₀ T := by
  obtain ⟨ψ,hp,hcone,hone⟩ := phase_cut hk hout
  obtain ⟨W,_,hw⟩ := decay_operator
  obtain ⟨b,hb,hsub,hdecay⟩ := rapid hc law hm hu hf H hs h₀ hT hk harr hp hone hw
  exact ⟨b,W,hb,⟨Complex.ofRealCLM.contDiff.comp hb.smooth,
    fun z hz => hcone.2 z (hsub hz)⟩,hw,hdecay⟩

#print axioms physical

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.Terminal
end
