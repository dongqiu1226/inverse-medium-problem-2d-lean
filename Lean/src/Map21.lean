import ObservedBand21
/-! Pass the physical representative used for all three sections to
the Section 2–4 construction. Extract the paper formulation at the
actual compact momentum window, including both prior regimes. -/
noncomputable section
open Set Filter MeasureTheory
open Helmholtz.Data Helmholtz.HourD
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.StaticConstruction.Standard
open Helmholtz.Nontrapping.ShellGain
open Helmholtz.Nontrapping.PhysicalPrior
open Helmholtz.Nontrapping.ShellGain.Elliptic
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Paper.Window (HankelProfile)

open Helmholtz.Simple.Diff.Regularization
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Concentration.Shortening.Rounding.Trace (contrast lifted powerEnergy)
open Helmholtz.Concentration.Shortening.Rounding.Evolution (SurfaceTheorem SignedCollar)
open Helmholtz.Nontrapping.ShellGain.Annulus (Annular general)
open Helmholtz.Concentration.Shortening.Rounding.Trace (SmoothComposition)
open scoped ContDiff Topology
namespace Helmholtz.Main
set_option maxHeartbeats 4000000


open SectionThree (reading_unique)
open Helmholtz.Concentration.Virial (convergesC1)
open Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
open Evaluation.DiskScale (LaplaceInterior LocalEmbedding physical_interior)
open Helmholtz.Nontrapping.ShellGain.Measured (PaperAt common_observation)


def MeasuredFamilies (Y : Radial.Profile) (F : Forward) (Q : Quantizer) : Prop :=
  ∀ (A : Set Medium) (l u M : ℝ), 0 < l →
    (∀ n ∈ A, ∀ x, l ≤ n.n x ∧ n.n x ≤ u) →
    (∀ m ∈ limits A l u, Helmholtz.Concentration.Shortening.Rounding.Coarse.Nontrapping m) →
    0 ≤ M → ((∀ n ∈ A, RealC11 M n) ∨ (∀ n ∈ A, PlaneH52 M n)) →
    SectionThree.FrequencyData A l u ∧
    ∀ Z : Set Phase, IsCompact Z → (∀ z ∈ Z, z.2 ≠ 0) → JointFamily Y F Q A l u M Z


theorem measured_families {Y : Radial.Profile} {Q : Quantizer}
    (shortening : SurfaceTheorem) (tube : SignedCollar) (composition : SmoothComposition)
    (c : ClassicalFacts Y) (left : Fixed.Left Q) (rules : Fixed.Euclidean.Rules Q)
    (speed : Terminal.FiniteSpeed) (lap : FreeLAP Y) (spec : PositiveSpectralTheorem)
    (hankel : ∃ V, HankelProfile 1 (Y 0) V)
    (H : LaplaceInterior) (L : LocalEmbedding)
    {F : Forward} (hF : ForwardProblem differentiableMedia F) : MeasuredFamilies Y F Q := by
  have o : CoreOptics := ⟨Peano.linearPeano,shortening,tube,composition⟩
  have hj := Helmholtz.Instability.P1HS.Cone.Source.BesselFlux.normalization c
  obtain ⟨e,q⟩ := physical_interior H L
  obtain ⟨V,hV⟩ := hankel
  have two := HankelJets.two_orders c.relations c.hankel hV
  intro A l u M hl hu hn hM hp
  have freq : SectionThree.FrequencyData A l u := by
    rcases hp with h|h
    · exact SectionThree.frequency_data shortening tube composition c hl hu (show 0 ≤ 5*M by positivity)
        (fun n hn => Or.inl ((h n hn).full hM)) hn
    exact SectionThree.frequency_data shortening tube composition c hl hu hM
      (fun n hn => Or.inr (h n hn)) hn
  refine ⟨freq,?_⟩
  intro Z hk hz
  have prior : ∀ n ∈ A, C11 M n ∨ Sobolev (5/2) M n := by
    intro n h
    exact hp.imp (fun a => (prior_c11 hM).mpr (a n h)) (fun b => (prior_h52 hM).mpr (b n h))
  obtain ⟨_,_,hd,_⟩ := SectionTwo.joint_modulus o hM prior
  have hf : ForwardProblem A F := fun n h => hF n (hd n h)
  obtain ⟨S,D,v,hs,hZ,⟨U,J,K,E⟩,rest⟩ :=
    common_observation o c hj two rules e q speed lap spec ⟨V,hV⟩ hl hu hn hM hp hk hz
  have h := rates_in_experiment o c hl hu (escapes_of_limits hu hn) hM hf E
  refine ⟨hf,S,D,v,hs,hZ,⟨U,J,K,E⟩,Evaluation.rough_decay E e hu,
    Evaluation.short_action E left,?_,?_,rest⟩
  · intro p
    exact ⟨h.1 p,readings_in_experiment c hf (h.1 p)⟩
  intro p
  exact ⟨h.2 p,readings_in_experiment c hf (h.2 p)⟩


variable {Y : Radial.Profile} {Q : Quantizer} {F : Forward}

theorem MeasuredFamilies.all (m : MeasuredFamilies Y F Q) : AllFamilies Y F Q :=
  fun A l u M hl hu hn hM hp => (m A l u M hl hu hn hM hp).2

theorem MeasuredFamilies.increasing (m : MeasuredFamilies Y F Q) : IncreasingStability F := by
  intro S a b M ha hb he hM
  have hn : ∀ n ∈ limits S a b, Helmholtz.Concentration.Shortening.Rounding.Coarse.Nontrapping n :=
    fun n h => he n h.1 h.2.2
  let Z : Set Phase := Metric.closedBall (0:Plane) 2 ×ˢ Metric.sphere (0:Plane) 1
  have hk : IsCompact Z := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hz : ∀ p ∈ Z, p.2 ≠ 0 := by
    intro p hp h
    have ht : dist p.2 0 = 1 := hp.2
    simp [h] at ht
  constructor
  · intro hp
    obtain ⟨_,_,_,_,_,_,_,_,_,rates,_⟩ := m.all S a b M ha hb hn hM
      (Or.inl (fun n h => (prior_c11 hM).mp (hp n h))) Z hk hz
    exact (rates hp).1
  intro hp
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rates,_⟩ := m.all S a b M ha hb hn hM
    (Or.inr (fun n h => (prior_h52 hM).mp (hp n h))) Z hk hz
  exact (rates hp).1

#print axioms measured_families
#print axioms MeasuredFamilies.increasing
end Helmholtz.Main
end
