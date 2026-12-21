import FinishB1Optics
import FinishB1Rigidity
import FinishB1Operators

/-! Use one observation radius, one optical distance and one physical
Green kernel for Lemmas 5.1 through 5.3. The short strip has twice
the width used in the separated-pair estimate. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Metric
open Helmholtz.Data (Medium Plane Forward)
open Helmholtz.Interfaces (SimpleFamily)
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.HourD (ClassicalFacts CoreOptics BesselNormalization geometry_simple)
open Helmholtz.Simple.Diff.Smoothing (SmoothBound)
open Helmholtz.Paper.WKB (TwoOrders)
open Helmholtz.Simple.PhaseLift.Single (freeShort boundaryPoint)
open Helmholtz.Simple.OpticalComparison (period)
open Helmholtz.Optimality.AngularParity.Disk.Wide (PhysicalSynthesis lemma_5_1)
open Helmholtz.Simple.Upper.Uniform (layout ActualRemainder RealCoefficients lemma_5_2_actual)
open scoped Real
set_option maxHeartbeats 4300000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {S : Set Medium} {hs : SimpleFamily S} {H : Radial.Profile} {γ A : ℝ} {F : Forward}

theorem Collar.short_twice (d : Collar hs γ) (n : Medium) :
    freeShort (boundaryPoint (reference d).b) (4*(layout d).r)
      (times (reference d) n) := by
  have hg := d.pos
  apply common_strip ((reference d).hd.trans (reference d).hb) n
  change 4 * (γ/16) ≤ 1+γ-1
  linarith

def CommonCircle (d : Collar hs γ) (q : Observation) (F : Forward) :=
  let s := reference d
  1 < s.b ∧ 0 < 4*(layout d).r ∧ PhysicalSynthesis s q S F ∧ RealCoefficients d ∧
  ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ n ∈ S,
    freeShort (boundaryPoint s.b) (4*(layout d).r) (times s n) ∧
    (∀ k : ℝ, 1 ≤ k → ActualRemainder d q C B n k) ∧
    ∀ m ∈ S,
      2*π*(∫ x in ball (0:Plane) s.b, (Real.sqrt (n.n x)-Real.sqrt (m.n x))^2) ≤
        PhaseLift.energy (period s.b) (PhaseLift.tangent (timeGap s n m))

theorem Collar.common_circle (d : Collar hs γ) (hne : S.Nonempty)
    (hf : SmoothBound S A) (o : CoreOptics) (fo : OpticalFormulas H)
    (hn : NormalVariationFormula) (c : ClassicalFacts H) (hj : BesselNormalization H)
    (h₂ : TwoOrders H) (f : ForwardProblem S F) :
    ∃ q : Observation, CommonCircle d (canonicalObservationE c h₂ q) F := by
  obtain ⟨h,q,C,B,hC,hB,hu⟩ := lemma_5_2_actual d hne hf o fo hn c h₂
  have h₁ := lemma_5_1 c hj h₂ (reference d) f (geometry_simple o.expand hs) q
  have h₂' := (reference d).hd.trans (reference d).hb
  refine ⟨q,h₂',mul_pos (by norm_num) (layout d).small,h₁,h,C,B,hC,hB,?_⟩
  intro n hmem
  exact ⟨d.short_twice n,hu n hmem,fun _ hm => d.rigidity_area fo.santalo hmem hm⟩

theorem common_circle_exists (hs : SimpleFamily S) (hne : S.Nonempty)
    (hf : SmoothBound S A) (o : CoreOptics) (fo : OpticalFormulas H)
    (hn : NormalVariationFormula) (c : ClassicalFacts H) (hj : BesselNormalization H)
    (h₂ : TwoOrders H) (f : ForwardProblem S F) :
    ∃ (γ : ℝ) (d : Collar hs γ) (q : Observation),
      CommonCircle d (canonicalObservationE c h₂ q) F := by
  obtain ⟨γ,d⟩ := collar_exists hs hne
  exact ⟨γ,d,d.common_circle hne hf o fo hn c hj h₂ f⟩

#print axioms Collar.short_twice
#print axioms Collar.common_circle
#print axioms common_circle_exists
end Helmholtz.Simple.Upper.Incoming.Boundary
end
