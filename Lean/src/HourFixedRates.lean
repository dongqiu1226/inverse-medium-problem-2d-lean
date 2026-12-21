import HourSharp
import HourBSurvey

/- §5. Recover the two data estimates from one parametrix and from
ray information which is independent of the scattering operator. -/
noncomputable section
namespace Helmholtz.Simple.Diff
open Filter Helmholtz.Data Helmholtz.P1S5Flow Helmholtz.HourD
open Helmholtz.Concentration.P1S5Geometry (ChordObservation)
open Helmholtz.Concentration.BTwo.Ge.BVP
open Helmholtz.Interfaces (SimpleFamily)
variable {F : Forward} {l : ℕ} {β ε B W : ℝ} {H : Radial.Profile} {S : Set Medium}

theorem fixed_upper (hb : 0 < β) (hv : β ≤ 1) (he : 0 ≤ ε)
    (hm : 5 ≤ (l:ℝ)+β) (hS : S ⊆ regular l β ε) (hs : SimpleFamily S)
    (o : OpticalFacts) (c : ClassicalFacts H) (hj : BesselNormalization H)
    (f : Acoustic.ForwardProblem S F) (h : Upper.FixedOptics H S ((l:ℝ)+β)) :
    UpperRates S F ((l:ℝ)+β) :=
  simple_upper hb hv he hm hS hs o c f
    (Upper.survey_of_fixed c hj (geometry_simple o hs) f h)

theorem fixed_rates
    (hb : 0 < β) (hv : β ≤ 1) (he : 0 < ε) (hs : ε ≤ 1/3)
    (hm : 5 ≤ (l:ℝ)+β) (hB : 1 ≤ B) (hW : 0 < W)
    (o : OpticalFacts) (c : ClassicalFacts H) (hj : BesselNormalization H)
    (f : Acoustic.ForwardProblem (smallClass l β ε) F)
    (ho : PathOmega) (hi : SmoothContraction) (hd : SmoothInitialValue)
    (h : Upper.FixedOptics H (smallClass l β ε) ((l:ℝ)+β))
    (hopt : ChordObservation B (smallClass l β ε) F W) :
    UpperRates (smallClass l β ε) F ((l:ℝ)+β) ∧ SharpRates (smallClass l β ε) F ((l:ℝ)+β) := by
  have hl : 2 ≤ l := by exact_mod_cast (by linarith : (2:ℝ) ≤ l)
  have g := geometry_regular o hl he.le hs (small_regular (β := β))
  exact small_rates hb hv he hs hm hB hW o c f ho hi hd
    (Upper.survey_of_fixed c hj g f h) hopt

end Helmholtz.Simple.Diff
end
