import NextB2Variations
import NextA2Optics
import NextD1Optical
import NextB1Fan
import WFB3Samples

/-! §5. Explicit remaining geometric hypotheses for the upper
and the sharp estimates. Neither the half-order inequality nor
a measured stationary-phase atlas occurs in these data. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming
open Set Filter
open Helmholtz.Data (Medium Forward)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Prior Helmholtz.P1S5Flow
open Helmholtz.HourD (ClassicalFacts BesselNormalization CoreOptics)
open Helmholtz.Paper.WKB (TwoOrders)
open Helmholtz.Concentration.BTwo.Ge.BVP
open Defect Defect.Cone Boundary
set_option maxHeartbeats 3500000

structure OpticalFormulas (Y : Radial.Profile) : Prop where
  laws : OpticalLaws Y
  sign : JacobiSignFormula
  polar : PolarJacobiFormula
  santalo : SantaloIdentity

structure DiskData (S : Set Medium) (m : ℝ) where
  hs : SimpleFamily S
  s : Survey
  g : Layout s
  o : Observation
  R : ℝ
  aligned : Aligned s R
  simple : ∀ a, SimpleDisc (media hs a) R
  jets : @Jets.PolarJets (Param S) (TopologicalSpace.metrizableSpaceMetric _) (media hs) R
  launches : ∀ a, BoundaryLaunchFamily s.b (media hs a)
  times : GeometricTimes s o S m
  frames : ∃ A B M δ : ℝ, 0 < A ∧ 0 ≤ B ∧ 0 < δ ∧
    ∀ a ∈ S, ∀ d : SmoothDisk a R,
      HalfOrder.Variation.Frame s S a A B M R δ aligned.radius d
  waves : WaveGeometry g hs

variable {Y : Radial.Profile} {F : Forward} {l : ℕ} {β ε : ℝ} {S : Set Medium}

theorem DiskData.measured (d : DiskData S ((l:ℝ)+β)) (hne : S.Nonempty)
    (fo : OpticalFormulas Y) (c : ClassicalFacts Y) : OpticalAtlas Y S l β := by
  have hR := (d.s.hd.trans d.s.hb).trans d.aligned.radius
  have p := polar_regular fo.sign d.hs hR d.simple d.jets
  obtain ⟨A,B,M,δ,hA,hB,hδ,hf⟩ := d.frames
  have hv := HalfOrder.Variation.regular_variations p hne d.aligned.radius hA hB hδ hf
  exact d.waves.measured fo.laws c.relations hne d.aligned.radius d.aligned.jacobi p
    (p.fan fo.polar fo.santalo hne d.aligned) d.launches hv d.times

theorem simple_upper (hb : 0 < β) (hv : β ≤ 1) (he : 0 ≤ ε)
    (hm : 5 ≤ (l:ℝ)+β) (hS : S ⊆ Diff.regular l β ε)
    (o : CoreOptics) (c : ClassicalFacts Y) (hj : BesselNormalization Y)
    (h₂ : TwoOrders Y) (fo : OpticalFormulas Y) (f : Acoustic.ForwardProblem S F)
    (hd : S.Nonempty → Nonempty (DiskData S ((l:ℝ)+β))) :
    Diff.UpperRates S F ((l:ℝ)+β) := by
  by_cases hne : S.Nonempty
  · obtain ⟨d⟩ := hd hne
    exact Diff.Launched.measured_upper hb hv he hm hS o.expand c hj h₂ f (d.measured hne fo c)
  exact ⟨1,zero_lt_one,fun _ _ u hu => (hne ⟨u,hu⟩).elim⟩

theorem simple_sharp (hb : 0 < β) (hv : β ≤ 1) (he : 0 < ε)
    (hm : 5 ≤ (l:ℝ)+β) (o : CoreOptics) (c : ClassicalFacts Y)
    (hj : BesselNormalization Y) (h₂ : TwoOrders Y) (fo : OpticalFormulas Y)
    (f : Acoustic.ForwardProblem (smallClass l β ε) F)
    (ho : PathOmega) (hi : SmoothContraction) (hd : SmoothInitialValue)
    (d : DiskData (smallClass l β ε) ((l:ℝ)+β)) :
    Diff.UpperRates (smallClass l β ε) F ((l:ℝ)+β) ∧
      Diff.SharpRates (smallClass l β ε) F ((l:ℝ)+β) := by
  obtain ⟨u,hu,_⟩ := smallClass_distinct hm hb hv he
  exact Diff.Launched.measured_rates hb hv he hm o.expand c hj h₂ f ho hi hd
    (d.measured ⟨u,hu⟩ fo c)

#print axioms simple_upper
#print axioms simple_sharp
end Helmholtz.Simple.Upper.Incoming
end
