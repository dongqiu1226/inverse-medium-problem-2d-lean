import HourOpticalRates
import HourECharts
import HourBMeasured

/-! Theorem 1.2. The launch charts fix the observation circle for the
upper bound and both lower witnesses. The optical atlas also gives
simplicity of the whole family, so no second simplicity witness is
required. -/
noncomputable section
namespace Helmholtz.Simple.Diff.Launched
open Filter Helmholtz.Data Helmholtz.P1S5Flow Helmholtz.HourD
open Helmholtz.Simple.Upper.Incoming (GeometricAtlasE OpticalAtlas)
open Helmholtz.Paper.WKB (TwoOrders)
open Helmholtz.Concentration.BTwo.Ge.BVP
open Helmholtz.Interfaces (SimpleFamily)
set_option maxHeartbeats 2800000

variable {F : Forward} {l : ℕ} {β ε : ℝ} {H : Radial.Profile} {S : Set Medium}

theorem simple (h : GeometricAtlasE H S l β) : SimpleFamily S := by
  obtain ⟨hs,_⟩ := h
  exact hs

theorem upper (hb : 0 < β) (hv : β ≤ 1) (he : 0 ≤ ε) (hm : 5 ≤ (l:ℝ)+β)
    (hS : S ⊆ regular l β ε) (o : OpticalFacts) (c : ClassicalFacts H)
    (hj : BesselNormalization H) (h₂ : TwoOrders H)
    (f : Acoustic.ForwardProblem S F) (h : GeometricAtlasE H S l β) :
    UpperRates S F ((l:ℝ)+β) :=
  optical_upper hb hv he hm hS (simple h) o c hj f
    (h.optics c h₂ (geometry_simple o (simple h)) hS hb hv he)

theorem rates (hb : 0 < β) (hv : β ≤ 1) (he : 0 < ε) (hs : ε ≤ 1/3)
    (hm : 5 ≤ (l:ℝ)+β) (o : OpticalFacts) (c : ClassicalFacts H)
    (hj : BesselNormalization H) (h₂ : TwoOrders H)
    (f : Acoustic.ForwardProblem (smallClass l β ε) F)
    (ho : PathOmega) (hi : SmoothContraction) (hd : SmoothInitialValue)
    (h : GeometricAtlasE H (smallClass l β ε) l β) :
    UpperRates (smallClass l β ε) F ((l:ℝ)+β) ∧
      SharpRates (smallClass l β ε) F ((l:ℝ)+β) :=
  optical_rates hb hv he hs hm o c hj f ho hi hd
    (h.optics c h₂ (geometry_simple o (simple h)) small_regular hb hv he.le)

theorem measured_upper (hb : 0 < β) (hv : β ≤ 1) (he : 0 ≤ ε) (hm : 5 ≤ (l:ℝ)+β)
    (hS : S ⊆ regular l β ε) (o : OpticalFacts) (c : ClassicalFacts H)
    (hj : BesselNormalization H) (h₂ : TwoOrders H)
    (f : Acoustic.ForwardProblem S F) (h : OpticalAtlas H S l β) :
    UpperRates S F ((l:ℝ)+β) :=
  upper hb hv he hm hS o c hj h₂ f h.geometry

/-- Once a measured atlas on the family is supplied, use the family
geometry directly. The cutoff on the *witness* radius is chosen inside
sharpE_physical after the circle has been fixed. -/
theorem measured_rates (hb : 0 < β) (hv : β ≤ 1) (he : 0 < ε)
    (hm : 5 ≤ (l:ℝ)+β) (o : OpticalFacts) (c : ClassicalFacts H)
    (hj : BesselNormalization H) (h₂ : TwoOrders H)
    (f : Acoustic.ForwardProblem (smallClass l β ε) F)
    (ho : PathOmega) (hi : SmoothContraction) (hd : SmoothInitialValue)
    (h : OpticalAtlas H (smallClass l β ε) l β) :
    UpperRates (smallClass l β ε) F ((l:ℝ)+β) ∧
      SharpRates (smallClass l β ε) F ((l:ℝ)+β) := by
  have g := geometry_simple o (simple h.geometry)
  have geometry := h.geometry.optics c h₂ g small_regular hb hv he.le
  obtain ⟨p,hp⟩ := survey_geometry hb hv he.le hm small_regular
    (Upper.optical_survey c hj g f geometry)
  obtain ⟨q,_,_,_,hq⟩ := physical_analytic rfl hb hv he.le small_regular hp c g f
  obtain ⟨r,_,_,_,hr⟩ := regular_input small_regular hq
  refine ⟨upper_from_geometric rfl hb hv he.le small_regular hp c g f,r,?_⟩
  intro D d hD hd'
  exact sharpE_physical c f g geometry rfl hb hv he hD hd' hr (affine_from_analysis ho hi hd)

#print axioms upper
#print axioms rates
#print axioms measured_upper
#print axioms measured_rates
end Helmholtz.Simple.Diff.Launched
end
