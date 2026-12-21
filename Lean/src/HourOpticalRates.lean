import HourFixedRates
import HourESharp

/- The upper bound and both sets of lower witnesses are now based on
one choice of optical data. No additional chord observation is used. -/
noncomputable section
namespace Helmholtz.Simple.Diff
open Filter Helmholtz.Data Helmholtz.P1S5Flow Helmholtz.HourD
open Helmholtz.Concentration.BTwo.Ge.BVP
open Helmholtz.Interfaces (SimpleFamily)
variable {F : Forward} {l : ℕ} {β ε : ℝ} {H : Radial.Profile} {S : Set Medium}

theorem optical_upper (hb : 0 < β) (hv : β ≤ 1) (he : 0 ≤ ε)
    (hm : 5 ≤ (l:ℝ)+β) (hS : S ⊆ regular l β ε) (hs : SimpleFamily S)
    (o : OpticalFacts) (c : ClassicalFacts H) (hj : BesselNormalization H)
    (f : Acoustic.ForwardProblem S F) (h : Upper.OpticalConstruction H S ((l:ℝ)+β)) :
    UpperRates S F ((l:ℝ)+β) :=
  fixed_upper hb hv he hm hS hs o c hj f (Upper.optical_fixed c (geometry_simple o hs) h)

theorem optical_rates
    (hb : 0 < β) (hv : β ≤ 1) (he : 0 < ε) (hs : ε ≤ 1/3)
    (hm : 5 ≤ (l:ℝ)+β) (o : OpticalFacts) (c : ClassicalFacts H) (hj : BesselNormalization H)
    (f : Acoustic.ForwardProblem (smallClass l β ε) F)
    (ho : PathOmega) (hi : SmoothContraction) (hd : SmoothInitialValue)
    (h : Upper.OpticalConstruction H (smallClass l β ε) ((l:ℝ)+β)) :
    UpperRates (smallClass l β ε) F ((l:ℝ)+β) ∧ SharpRates (smallClass l β ε) F ((l:ℝ)+β) := by
  have hl : 2 ≤ l := by exact_mod_cast (by linarith : (2:ℝ) ≤ l)
  have g := geometry_regular o hl he.le hs (small_regular (β := β))
  obtain ⟨p,hp⟩ := survey_geometry hb hv he.le hm small_regular (Upper.optical_survey c hj g f h)
  obtain ⟨q,_,_,_,hq⟩ := physical_analytic rfl hb hv he.le small_regular hp c g f
  obtain ⟨r,_,_,_,hr⟩ := regular_input small_regular hq
  refine ⟨upper_from_geometric rfl hb hv he.le small_regular hp c g f,r,?_⟩
  intro D d hD hd'
  exact sharpE_physical c f g h rfl hb hv he hD hd' hr (affine_from_analysis ho hi hd)

end Helmholtz.Simple.Diff
end
