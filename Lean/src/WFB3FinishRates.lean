import WFB3FinishForward
import NextD1Reference

/-! main.tex, Theorem 1.2. The original prior need not be smooth.
Only the auxiliary instruments are constructed on smooth classes.
All limiting witnesses and the moduli use the prescribed physical map.
The remaining smooth geometric inputs are explicit in the statements. -/
noncomputable section
namespace Helmholtz.Simple.Diff.Regularization
open Set Filter
open scoped ContDiff
open Helmholtz.Data Helmholtz.HourD Helmholtz.Interfaces
open Helmholtz.P1S5Flow
open Helmholtz.Paper.WKB (TwoOrders)
open Helmholtz.Instability.P1HS.Cone.Source (ExteriorExpansion)
open Helmholtz.Concentration.BTwo.Ge (AffineDisk)
open Helmholtz.Concentration.BTwo.Ge.BVP (SmoothInitialValue PathOmega SmoothContraction
  affine_from_analysis)
open Helmholtz.Simple.Upper.Incoming Helmholtz.Simple.Upper.Incoming.Boundary
open Smoothing (SmoothBound Approx OpenDisks smooth_family_exact smooth_small)
set_option maxHeartbeats 3500000

variable {F : Forward} {H : Radial.Profile} {S U : Set Medium}
  {l : ℕ} {β ε : ℝ}

theorem upper (hb : 0 < β) (hv : β ≤ 1) (he : 0 ≤ ε) (hm : 5 ≤ (l:ℝ)+β)
    (hS : S ⊆ regular l β ε) (hs : SimpleFamily S)
    (o : CoreOptics) (c : ClassicalFacts H) (hj : BesselNormalization H)
    (h₂ : TwoOrders H) (fo : OpticalFormulas H) (hn : NormalVariationFormula)
    (f : Acoustic.ForwardProblem S F) (d : FixedIncident) (ex : ExteriorExpansion)
    (op : OpenDisks)
    (geo : ∀ U : Set Medium, U.Nonempty → SimpleFamily U → U ⊆ regular l β ε →
      ∀ B : ℝ, 1 ≤ B → SmoothBound U B → Nonempty (RawGeometry U ((l:ℝ)+β))) :
    UpperRates S F ((l:ℝ)+β) := by
  obtain ⟨U,B,hB,hU,hr,hb',hp⟩ := smooth_family_exact op hs hb hv he hm hS
  obtain ⟨G,g⟩ := auxiliary_map d ex c hb'
  have ht := data_limit c f g (geometry_simple o.expand hs)
    (geometry_simple o.expand hU) (dense_of_approx hp)
  exact simple_upper_limit hb hv he hm hr o c hj h₂ fo g hn
    (fun h => geo U h hU hr B hB hb') ht

theorem small_rates_smooth (hb : 0 < β) (hv : β ≤ 1) (he : 0 < ε)
    (hm : 5 ≤ (l:ℝ)+β) (hs : SimpleFamily (smallClass l β ε))
    (o : CoreOptics) (c : ClassicalFacts H) (hj : BesselNormalization H)
    (h₂ : TwoOrders H) (fo : OpticalFormulas H) (hn : NormalVariationFormula)
    (f : Acoustic.ForwardProblem (smallClass l β ε) F) (ha : AffineDisk)
    (hU : SimpleFamily U) (hu : U ⊆ smallClass l β ε)
    (hd : ∀ e, 0 < e → e ≤ ε → Approx (smallClass l β e) (U ∩ smallClass l β e))
    (raw : U.Nonempty → Nonempty (RawGeometry U ((l:ℝ)+β))) :
    UpperRates (smallClass l β ε) F ((l:ℝ)+β) ∧
      SharpRates (smallClass l β ε) F ((l:ℝ)+β) := by
  have hf : Acoustic.ForwardProblem U F := fun n h => f n (hu h)
  have hl : 2 ≤ l := by exact_mod_cast (by linarith : (2:ℝ) ≤ (l:ℝ))
  have hp := hd ε he le_rfl
  have hne : U.Nonempty := by
    obtain ⟨a,ha,_⟩ := smallClass_distinct hm hb hv he
    obtain ⟨u,h,_⟩ := hp a ha
    exact ⟨u 0,(h 0).1⟩
  have dense : Dense (smallClass l β ε) U := by
    intro a h
    obtain ⟨u,hu,h₂,h₀,_⟩ := hp a h
    exact ⟨u,fun i => (hu i).1,h₂,h₀⟩
  have gs := geometry_simple o.expand hs
  have gu := geometry_simple o.expand hU
  have hr : U ⊆ regular l β ε := hu.trans small_regular
  obtain ⟨p⟩ := raw hne
  obtain ⟨d⟩ := p.disk hne fo hn
  have atlas := d.measured hne fo c
  have opt := atlas.geometry.optics c h₂ gu hr hb hv he.le
  have upperU := optical_upper hb hv he.le hm hr hU o.expand c hj hf opt
  have main := upperU.of_approximation hm (data_limit c f hf gs gu dense).band
  obtain ⟨e,B,W,he',heε,hB,hW,hch⟩ := choose_chord c gs gu f hf hl he opt hd
  exact ⟨main,sharp_from_chord c f hm hb hv he' heε hB hW hch ha gs main⟩

theorem small_rates (hb : 0 < β) (hv : β ≤ 1) (he : 0 < ε)
    (hm : 5 ≤ (l:ℝ)+β) (hs : SimpleFamily (smallClass l β ε))
    (o : CoreOptics) (c : ClassicalFacts H) (hj : BesselNormalization H)
    (h₂ : TwoOrders H) (fo : OpticalFormulas H) (hn : NormalVariationFormula)
    (f : Acoustic.ForwardProblem (smallClass l β ε) F)
    (ho : PathOmega) (hi : SmoothContraction) (hiv : SmoothInitialValue)
    (geo : ∀ U : Set Medium, U.Nonempty → SimpleFamily U → U ⊆ regular l β ε →
      ∀ B : ℝ, 1 ≤ B → SmoothBound U B → Nonempty (RawGeometry U ((l:ℝ)+β))) :
    UpperRates (smallClass l β ε) F ((l:ℝ)+β) ∧
      SharpRates (smallClass l β ε) F ((l:ℝ)+β) := by
  obtain ⟨U,B,_,hU,hu,hb',hd⟩ := smooth_small hs hb hv he hm
  exact small_rates_smooth hb hv he hm hs o c hj h₂ fo hn f
    (affine_from_analysis ho hi hiv) hU hu hd
    (fun h => geo U h hU (hu.trans small_regular) (max 1 B) (le_max_left _ _)
      (hb'.mono (le_max_right _ _)))

#print axioms upper
#print axioms small_rates
end Helmholtz.Simple.Diff.Regularization
end
