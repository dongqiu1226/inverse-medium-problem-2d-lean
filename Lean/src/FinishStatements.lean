import WFB3FinishIndependence
import FinishAStability
import WFC3FinishDetection

/-! The three claims in Section 1 with a common physical observation map.
There is no optical atlas, auxiliary resolvent or symbol family in the
claims. SimpleLimits tests all C² limits before identifying their
positive representatives as media. -/
noncomputable section
namespace Helmholtz.Main
open Set Filter
open scoped ContDiff
open Helmholtz.Data Helmholtz.HourD
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Nontrapping.PhysicalPrior (C11 Sobolev)
open Helmholtz.P1S5Flow (smallClass)
open Helmholtz.Simple.Diff
open Helmholtz.Simple.Diff.Regularization
open Helmholtz.Critical.WFC0
open Helmholtz.StaticConstruction.Standard
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Paper.Window (HankelProfile)
set_option maxHeartbeats 3200000

def IncreasingStability (F : Forward) :=
  ∀ (S : Set Medium) (a b M : ℝ), 0 < a →
    (∀ n ∈ S, ∀ x, a ≤ n.n x ∧ n.n x ≤ b) → Escapes S → 0 ≤ M →
      ((∀ n ∈ S, C11 M n) → PaperRates S F 2 (4/5) 2) ∧
      ((∀ n ∈ S, Sobolev (5/2) M n) → PaperRates S F (5/2) (3/4) (3/2))

def SimpleStability (F : Forward) :=
  ∀ (l : ℕ) (β : ℝ), 0 < β → β ≤ 1 → 5 ≤ (l:ℝ)+β →
    (∀ (S : Set Medium) (M : ℝ), 0 ≤ M → S ⊆ regular l β M → SimpleLimits S →
      UpperRates S F ((l:ℝ)+β) ∧
      (∀ K : ℝ, 2 ≤ K → ∀ a ∈ S, ∀ b ∈ S, onMean F K 0 a b → a = b) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ G : Forward, ForwardProblem S G →
        BothCosts S G ((l:ℝ)+β) C) ∧
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε ≤ η →
      let S := smallClass l β ε
      SimpleLimits S ∧ UpperRates S F ((l:ℝ)+β) ∧ SharpRates S F ((l:ℝ)+β) ∧
      ∀ G : Forward, ForwardProblem S G → SharpRates S G ((l:ℝ)+β)

def HighWindowFailure (F : Forward) :=
  ∀ ε : ℝ, 0 < ε → Conclusion ε F ∧ Detection ε F ∧
    ∀ p θ : ℝ, 0 < p → 0 < θ → Corollary ε p θ F

structure Paper (F : Forward) : Prop where
  physical : ForwardProblem differentiableMedia F
  unique : ∀ S ⊆ differentiableMedia, ∀ G : Forward, ForwardProblem S G → Agrees S F G
  nontrapping : IncreasingStability F
  simple : SimpleStability F
  critical : HighWindowFailure F

variable {F : Forward} {H : Radial.Profile} {Q : Quantizer}

theorem forward_of_geometry (f : ForwardProblem differentiableMedia F)
    {S : Set Medium} (h : Geometry S) : ForwardProblem S F := by
  obtain ⟨_,_,_,_,_,reg,_⟩ := h
  exact fun n hn => f n (reg n hn).1

theorem nontrapping_part (o : CoreOptics) (c : ClassicalFacts H) (hj : BesselNormalization H)
    (p : Fixed.Left Q) (z : Fixed.Composition Q) (u : Fixed.Functional Q)
    (t : Fixed.ScalarTaylor) (l : Fixed.Lower Q) (speed : Terminal.FiniteSpeed)
    (lap : FreeLAP H) (spec : PositiveSpectralTheorem) (hankel : ∃ V, HankelProfile 1 (H 0) V)
    (f : ForwardProblem differentiableMedia F) : IncreasingStability F := by
  intro S a b M ha hb he hM
  constructor
  · intro hp
    have hf := forward_of_geometry f (geometry_c11 o.expand ha hb hM hp he)
    exact (theorem_1_1_physical o c hj p z u t l speed lap spec hankel ha hb he hM hf).1 hp
  intro hp
  have hf := forward_of_geometry f (geometry_h52 o.expand ha hb hM hp he)
  exact (theorem_1_1_physical o c hj p z u t l speed lap spec hankel ha hb he hM hf).2 hp

#print axioms nontrapping_part
end Helmholtz.Main
end
