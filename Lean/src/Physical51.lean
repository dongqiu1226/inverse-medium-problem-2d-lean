import WFB3FinishForward
import FinishB1Operators
import HourDSimple
import HourSource
import HourEIntegration
import CnOutside

noncomputable section
open Set Filter
open scoped Topology ContDiff
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces (SimpleFamily SimpleDisc)
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Concentration.Shortening.Rounding.Mollify (acceleration)
open Helmholtz.WaveWindow.Control
namespace Helmholtz.HourD

variable {A : Set Medium} {n : Medium} {m : Plane → ℝ} {a b M : ℝ}

open Helmholtz.Concentration.Shortening.Rounding.Evolution
theorem simple_three51 (shortening : SurfaceTheorem) (tube : SignedCollar) (h : SimpleDisc n 1)
    (ha : 0 < a) (hb : ∀ x, a ≤ n.n x ∧ n.n x ≤ b) (hl : JetLip M n.n) :
    LocalThree n.n := by
  obtain ⟨C,hd⟩ := first_bounds ha (fun x => (hb x).1) (fun x => (hb x).2)
    (exterior n) hl.1
  let D := max C M
  have hc : Coefficient n.n D :=
    ⟨hd.one.trans (le_max_left _ _),hl.1.differentiable one_ne_zero,hd.pos,
      fun x => (hd.upper x).trans (le_max_left _ _),
      fun x => (hd.inv x).trans (le_max_left _ _),
      fun x => (hd.grad x).trans (le_max_left _ _),
      fun x y => (hl.2 x y).trans (mul_le_mul_of_nonneg_right
        (le_max_right _ _) (norm_nonneg _))⟩
  exact convex_C11 shortening tube hc (exterior n) (simple_exit h hd)
    (by norm_num : (1:ℝ) < 3)

theorem geometry_simple51 (shortening : SurfaceTheorem) (tube : SignedCollar) (hs : SimpleFamily A) : Geometry A := by
  obtain ⟨B,hB,h⟩ := simple_lip hs
  have hb : 0 ≤ B := by linarith
  have he : ∃ a : ℝ, 0 < a ∧ ∀ u ∈ A, ∀ x, a ≤ u.n x ∧ u.n x ≤ B := by
    rcases A.eq_empty_or_nonempty with ha|ha
    · exact ⟨1,zero_lt_one,by simp [ha]⟩
    obtain ⟨a,ha',_,hl⟩ := P1S5Prior.uniform_positive hs ha
    refine ⟨a,ha',?_⟩
    intro u hu x
    obtain ⟨p,rfl⟩ := P1S5Prior.covers hs hu
    exact ⟨hl p x,(h _ hu).2 x⟩
  obtain ⟨a,ha,hb'⟩ := he
  refine from_limits ha hb' (show 0 ≤ 6*B by positivity)
    (fun u hu => (h u hu).1.1) (fun u hu => (h u hu).1.holder hb (exterior _)) ?_
  rintro m ⟨hd,hm,u,hu,ht⟩
  obtain ⟨n,rfl,hs'⟩ := simple_limit hs hu ht
  exact simple_three51 shortening tube hs' ha hm (JetLip.limit hd (fun i => (h _ (hu i)).1) ht)
end Helmholtz.HourD
end

noncomputable section
namespace Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.HourD Helmholtz.Data Helmholtz.Interfaces
open Helmholtz.Simple.Upper Helmholtz.Acoustic
open Helmholtz.Concentration.Shortening.Rounding.Evolution
open Helmholtz.Simple.Diff.Regularization (FixedIncident regular_map)
open Helmholtz.Instability.P1HS.Cone.Source (ExteriorExpansion)
open Helmholtz.Paper.WKB (TwoOrders)
open scoped ContDiff
set_option maxHeartbeats 2600000

def radiusSurvey (b : ℝ) (hb : 1 < b) : Survey :=
  ⟨b,(1+b)/2,1,1,1,by linarith,by linarith,one_pos,one_pos,
   fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩

def emptySettings : Observation :=
  ⟨5,1,1,1,1,1,1,1,1,1,1,1,one_pos,zero_le_one,zero_le_one,zero_le_one,
    one_pos,zero_le_one,zero_le_one,one_pos,0⟩

theorem physical51 {H : Helmholtz.Radial.Profile} (c : ClassicalFacts H)
    (hj : BesselNormalization H) (ht : TwoOrders H)
    (shortening : SurfaceTheorem) (tube : SignedCollar)
    (d : FixedIncident) (ex : ExteriorExpansion) :
    ∃ F : Forward, ∀ S : Set Medium, SimpleFamily S →
      ForwardProblem S F ∧ ∀ G : Forward, ForwardProblem S G →
      ∃ o : Observation, o.green = chosenGreenE c ht ∧
        (∀ s : Survey, PhysicalSynthesis s o S G) ∧
        ∀ b : ℝ, 1 < b → ∃ s : Survey, s.b = b ∧ PhysicalSynthesis s o S G := by
  obtain ⟨F,hF⟩ := regular_map (U:={n : Medium | ContDiff ℝ 1 n.n}) d ex c (fun _ h => h)
  refine ⟨F,?_⟩
  intro S hs
  have hg := geometry_simple51 shortening tube hs
  constructor
  · obtain ⟨_,_,_,_,_,h,_,_⟩ := hg
    exact fun n hn => hF n (h n hn).1
  intro G hG
  refine ⟨canonicalObservationE c ht emptySettings,rfl,fun s => lemma_5_1 c hj ht s hG hg emptySettings,?_⟩
  intro b hb
  exact ⟨radiusSurvey b hb,rfl,lemma_5_1 c hj ht _ hG hg emptySettings⟩

#print axioms geometry_simple51
#print axioms regular_map
#print axioms physical51
end Helmholtz.Optimality.AngularParity.Disk.Wide
end
