import HourEAssembly
import HourSurvey
import HourDRegular
import CloseRegular

/- §5. Use the physical upper bounds for the two sample problems,
   with thresholds chosen before taking the sharpness limit. -/
noncomputable section
namespace Helmholtz.Simple.Diff
open Filter Helmholtz.Data Helmholtz.P1S5Flow Helmholtz.HourD
open Helmholtz.Concentration.P1S5Geometry (ChordObservation)
open Helmholtz.Concentration.BTwo.Ge.BVP

def SharpRates (S : Set Medium) (F : Forward) (m : ℝ) : Prop :=
  ∃ q : Parameters m, ∀ D d : ℝ, 0 < D → 0 < d →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ K : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ K^(-d) →
      PaperOptimal S F energyError K δ D m (c/3) q.bandCost q.A
        ((δ/K)^(m/(m+1/2)) + δ^(m+1/2)) ∧
      PaperOptimal S F uniformError K δ D m (c/3) q.bandCost q.A
        ((δ/K)^(m/(m+3/2)) + δ^m)

theorem small_rates {F : Forward} {l : ℕ} {β ε B W : ℝ} {H : Radial.Profile}
    (hb : 0 < β) (hv : β ≤ 1) (he : 0 < ε) (hs : ε ≤ 1/3)
    (hm : 5 ≤ (l:ℝ)+β) (hB : 1 ≤ B) (hW : 0 < W)
    (o : OpticalFacts) (c : ClassicalFacts H) (f : Acoustic.ForwardProblem (smallClass l β ε) F)
    (ho : PathOmega) (hi : SmoothContraction) (hd : SmoothInitialValue)
    (h : SurveyData (smallClass l β ε) F ((l:ℝ)+β))
    (hopt : ChordObservation B (smallClass l β ε) F W) :
    UpperRates (smallClass l β ε) F ((l:ℝ)+β) ∧ SharpRates (smallClass l β ε) F ((l:ℝ)+β) := by
  have hl : 2 ≤ l := by exact_mod_cast (by linarith : (2:ℝ) ≤ l)
  have g := geometry_regular o hl he.le hs (small_regular (β := β))
  obtain ⟨p,hp⟩ := survey_geometry hb hv he.le hm small_regular h
  obtain ⟨q,_,_,_,hq⟩ := physical_analytic rfl hb hv he.le small_regular hp c g f
  obtain ⟨r,_,_,_,hr⟩ := regular_input small_regular hq
  refine ⟨upper_from_geometric rfl hb hv he.le small_regular hp c g f,r,?_⟩
  intro D d hD hd'
  exact sharpE_of_chord c f rfl hb hv he hB hW hD hd' hr (affine_from_analysis ho hi hd) hopt

end Helmholtz.Simple.Diff
end
