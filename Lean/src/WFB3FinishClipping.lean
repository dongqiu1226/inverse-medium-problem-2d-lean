import WFB3FinishGeometry
import FinishB1Paper

/-! The smooth reduction in main.tex 1442–1444 is used for Lemma 5.4.
The upper bounds in Section 1 are returned to the original class in
WFB3FinishRates. Here no survey or atlas is part of the data. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set
open Helmholtz.Data Helmholtz.HourD Helmholtz.Interfaces
open Helmholtz.Simple.Diff.Smoothing (SmoothBound)
open Helmholtz.Paper.WKB (TwoOrders)
set_option maxHeartbeats 2800000

theorem lemma_5_4_class {H : Radial.Profile} {S : Set Medium} {F : Forward}
    {l : ℕ} {β M B : ℝ} (o : CoreOptics) (c : ClassicalFacts H)
    (hj : BesselNormalization H) (h₂ : TwoOrders H)
    (fo : OpticalFormulas H) (hn : NormalVariationFormula)
    (hb : 0 < β) (hu : β ≤ 1) (hm : 5 ≤ (l:ℝ)+β) (hM : 0 ≤ M)
    (hs : SimpleFamily S) (hr : S ⊆ Diff.regular l β M)
    (hf : SmoothBound S B) (f : Acoustic.ForwardProblem S F) :
    Clipping S F ((l:ℝ)+β) := by
  by_cases hne : S.Nonempty
  · obtain ⟨g⟩ := measured_geometry hb hu hm o fo S hne hs hr (max 1 B) (le_max_left _ _)
      (hf.mono (le_max_right _ _))
    exact lemma_5_4 g hne fo hn c hj h₂ (geometry_simple o.expand hs) f hr hb hu hM hm
  exact ⟨2,1,by norm_num,one_pos,fun u hu => (hne ⟨u,hu⟩).elim⟩

#print axioms lemma_5_4_class
end Helmholtz.Simple.Upper.Incoming.Boundary
end
