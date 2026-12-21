import FinishB2Travel
import WFB3FinishGeometry
import FinishStatements

/-! main.tex, lines 225–284. The two upper bounds apply to the original
prior. The sharpness statements are simultaneous on every sufficiently
small ball. The threshold is chosen independently of the forward map,
the polynomial and exponential cutoffs and all observation frequencies. -/
noncomputable section
namespace Helmholtz.Main
open Set
open Helmholtz.Data Helmholtz.HourD Helmholtz.Interfaces
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.P1S5Flow (smallClass)
open Helmholtz.Paper.WKB (TwoOrders)
open Helmholtz.Instability.P1HS.Cone.Source (ExteriorExpansion)
open Helmholtz.Concentration.BTwo.Ge.BVP (SmoothInitialValue PathOmega smooth_contraction)
open Helmholtz.Simple.Diff
open Helmholtz.Simple.Diff.Regularization (FixedIncident differentiableMedia Agrees
  family_of_limits physical_restrict regular_inclusion)
open Helmholtz.Simple.Upper.Incoming Helmholtz.Simple.Upper.Incoming.Boundary
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 2048

variable {H : Radial.Profile}
  (o : CoreOptics) (c : ClassicalFacts H) (hj : BesselNormalization H)
  (h₂ : TwoOrders H) (fo : OpticalFormulas H) (hn : NormalVariationFormula)

include o c hj h₂ fo hn

theorem upper_simple_class {l : ℕ} {β M : ℝ} {S : Set Medium} {F : Forward}
    (d : FixedIncident) (ex : ExteriorExpansion)
    (hb : 0 < β) (hv : β ≤ 1) (hm : 5 ≤ (l:ℝ)+β) (hM : 0 ≤ M)
    (hS : S ⊆ regular l β M) (hs : SimpleFamily S) (hF : ForwardProblem S F) :
    UpperRates S F ((l:ℝ)+β) :=
  Regularization.upper hb hv hM hm hS hs o c hj h₂ fo hn hF d ex
    (Smoothing.simple_open o.peano) (measured_geometry hb hv hm o fo)

theorem sharp_simple_class (ho : PathOmega)
    (hiv : SmoothInitialValue) :
    ∃ η : ℝ, 0 < η ∧ ∀ (l : ℕ) (β ε : ℝ),
      0 < β → β ≤ 1 → 5 ≤ (l:ℝ)+β → 0 < ε → ε ≤ η →
      SimpleFamily (smallClass l β ε) ∧
      ∀ G : Forward, ForwardProblem (smallClass l β ε) G →
        UpperRates (smallClass l β ε) G ((l:ℝ)+β) ∧
        SharpRates (smallClass l β ε) G ((l:ℝ)+β) := by
  obtain ⟨η,hη,_,h⟩ := Smoothing.small_simple o.peano
  refine ⟨η,hη,?_⟩
  intro l β ε hb hv hm he hε
  have hs := h l β ε hb hv hm he.le hε
  refine ⟨hs,?_⟩
  intro G hG
  exact Regularization.small_rates hb hv he hm hs o c hj h₂ fo hn hG ho smooth_contraction hiv
    (measured_geometry hb hv hm o fo)

theorem theorem_1_2 (d : FixedIncident) (ex : ExteriorExpansion)
    (ho : PathOmega) (hiv : SmoothInitialValue)
    {l : ℕ} {β : ℝ} (hb : 0 < β) (hv : β ≤ 1) (hm : 5 ≤ (l:ℝ)+β) :
    (∀ (M : ℝ) (S : Set Medium) (F : Forward), 0 ≤ M → S ⊆ regular l β M →
      SimpleFamily S → ForwardProblem S F → UpperRates S F ((l:ℝ)+β)) ∧
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε ≤ η →
      SimpleFamily (smallClass l β ε) ∧
      ∀ G : Forward, ForwardProblem (smallClass l β ε) G →
        UpperRates (smallClass l β ε) G ((l:ℝ)+β) ∧
        SharpRates (smallClass l β ε) G ((l:ℝ)+β) := by
  constructor
  · intro M S F hM hS hs hF
    exact upper_simple_class o c hj h₂ fo hn d ex hb hv hm hM hS hs hF
  obtain ⟨η,hη,h⟩ := sharp_simple_class o c hj h₂ fo hn ho hiv
  exact ⟨η,hη,fun ε => h l β ε hb hv hm⟩

/-- The same upper constant works for every representative, and the
sharpness statements use the same measured map as the upper bound. -/
theorem simple_part (d : FixedIncident) (ex : ExteriorExpansion)
    (ho : PathOmega) (hiv : SmoothInitialValue)
    {F : Forward} (f : ForwardProblem differentiableMedia F)
    (uniq : ∀ S ⊆ differentiableMedia, ∀ G : Forward, ForwardProblem S G → Agrees S F G) :
    SimpleStability F := by
  intro l β hb hv hm
  have hl : 1 ≤ l := by exact_mod_cast (by linarith : (1:ℝ) ≤ (l:ℝ))
  obtain ⟨up,η,hη,sharp⟩ :=
    theorem_1_2 o c hj h₂ fo hn d ex ho hiv hb hv hm
  constructor
  · intro S M hM hS hlim
    have p := up M S F hM hS (family_of_limits hb hv hm hS hlim)
      (physical_restrict hv hm hS f)
    refine ⟨p,fun _ hk _ ha _ hb => p.unique_mean hm hk ha hb,?_⟩
    obtain ⟨C,hC,h⟩ := p
    exact ⟨C,hC,fun G g => (uniq S (regular_inclusion hl hS) G g).transfer_cost h⟩
  refine ⟨η,hη,?_⟩
  intro ε he hε
  obtain ⟨hs,h⟩ := sharp ε he hε
  have hS : smallClass l β ε ⊆ regular l β ε := small_regular
  obtain ⟨hu,hp⟩ := h F (physical_restrict hv hm hS f)
  exact ⟨hs.2,hu,hp,fun G g => (uniq _ (regular_inclusion hl hS) G g).transfer_sharp hp⟩

#print axioms simple_part
#print axioms upper_simple_class
#print axioms sharp_simple_class
#print axioms theorem_1_2
end Helmholtz.Main
end
