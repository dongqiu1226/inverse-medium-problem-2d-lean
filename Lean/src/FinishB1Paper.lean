import FinishB1Section

/-! Read off the full assertion of Lemma 5.4 from the physical survey.
The wavenumber remains a universally quantified real variable. Both
coefficients use the same threshold and the same circle. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set
open Helmholtz.Data (Forward Medium mismatch energyError)
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.HourD (ClassicalFacts BesselNormalization Geometry)
open Helmholtz.Simple.OpticalComparison (period)
open Helmholtz.Simple.PhaseLift.Single (twoNorm SplitAt)
open Helmholtz.Paper.WKB (TwoOrders)
open scoped Real
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

variable {S : Set Medium} {F : Forward} {m β ε : ℝ} {l : ℕ} {Y : Radial.Profile}

def Clipping (S : Set Medium) (F : Forward) (m : ℝ) :=
  ∃ r C : ℝ, 1 < r ∧ 0 < C ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ k : ℝ, 1 ≤ k →
      let w := Rigidity.time r a.n - Rigidity.time r b.n
      let D := mismatch F a b k+k⁻¹
      let Z := twoNorm (period r) w
      Z ≤ C * (D/k + D^(m+1)) ∧ energyError a b ≤ C*Z^((4:ℝ)/5) ∧
      SplitAt (period r) k D m C w

theorem clip_survey (h : Diff.SurveyData S F m) (hm : 5 ≤ m) : Clipping S F m := by
  obtain ⟨s,o,k₀,_,_,_,hs,_⟩ := h 1 one_pos
  refine ⟨s.b,PhaseBand.price o s k₀,s.hd.trans s.hb,PhaseBand.price_pos _ _ _,?_⟩
  intro a ha b hb k hk
  have hk' := zero_lt_one.trans_le hk
  have hx := PhaseBand.preliminary hs ha hb
  rcases le_total k₀ k with hv|hv
  · obtain ⟨hy,hsp⟩ := PhaseBand.above hs hm ha hb hk' hv
    exact ⟨hy,hx,hsp⟩
  obtain ⟨hy,hsp⟩ := PhaseBand.below hs ha hb hk' hv
  exact ⟨hy,hx,hsp⟩

theorem lemma_5_4 (g : RawGeometry S ((l:ℝ)+β)) (hne : S.Nonempty)
    (fo : OpticalFormulas Y) (hv : NormalVariationFormula)
    (c : ClassicalFacts Y) (hJ : BesselNormalization Y) (h₂ : TwoOrders Y)
    (hG : Geometry S) (hf : ForwardProblem S F) (hr : S ⊆ Diff.regular l β ε)
    (hb : 0 < β) (hu : β ≤ 1) (he : 0 ≤ ε) (hm : 5 ≤ (l:ℝ)+β) :
    Clipping S F ((l:ℝ)+β) := by
  obtain ⟨d⟩ := g.disk hne fo hv
  exact clip_survey ((d.measured hne fo c).survey c hJ h₂ hG hf hr hb hu he) hm

#print axioms Collar.lemma_5_2_geometry
#print axioms lemma_5_3
#print axioms lemma_5_4
end Helmholtz.Simple.Upper.Incoming.Boundary
end
