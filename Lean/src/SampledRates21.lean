import Standalone21

/-! Allow the physical representatives to be chosen separately at each
sample. A dense set in the prescribed band suffices for the same rates. -/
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



open Helmholtz.Simple.Diff.LowerAudit.Coefficients (distance distance_two distance_top)
open Helmholtz.Nontrapping (penalty)
open Helmholtz2D.Radius (radius)
open scoped ENNReal


def SampleBound (m n : Medium) (I : Set ℝ) (δ : ℝ) :=
  ∃ J : Set ℝ, J ⊆ I ∧ I ⊆ closure J ∧
    ∀ t ∈ J, ∃ G H : Forward, ForwardProblem {m} G ∧ ForwardProblem {n} H ∧
      observedError G H m n t ≤ δ

def SampledRates (S : Set Medium) (s r q : ℝ) :=
  (∀ k K₀ : ℝ, 0 < k → k < K₀ →
    ∃ C > (0:ℝ), ∀ m ∈ S, ∀ n ∈ S, 
    ∀ K δ : ℝ, K₀ ≤ K → 0 < δ → SampleBound m n (Icc k K) δ →
      distance 2 m.n n.n ≤ C * (δ + radius K δ ^ (-s)) ∧
      distance ∞ m.n n.n ≤ C * (δ ^ r + radius K δ ^ (-q))) ∧
  (∀ k K₀ α : ℝ, 0 < k → k < K₀ → 0 < α → α < 1 →
    ∃ σ C : ℝ, 0 < σ ∧ 0 < C ∧ ∀ m ∈ S, ∀ n ∈ S, 
    ∀ K κ δ : ℝ, K₀ ≤ K → k ≤ κ → κ ≤ α*K → 0 < δ →
      SampleBound m n (Icc κ K) δ →
      distance 2 m.n n.n ≤ C * (penalty σ κ k δ + radius K δ ^ (-s)) ∧
      distance ∞ m.n n.n ≤ C * (penalty σ κ k δ ^ r + radius K δ ^ (-q)))


variable {Y : Radial.Profile} {F : Forward} {S : Set Medium} {s r q : ℝ}

theorem SampleBound.extend {m n : Medium} {I : Set ℝ} {δ : ℝ}
    (h : SampleBound m n I δ) (c : ClassicalFacts Y) (p : Paper F)
    (hm : m ∈ differentiableMedia) (hn : n ∈ differentiableMedia) (hi : I ⊆ Ioi 0) :
    ∀ t ∈ I, observedError F F m n t ≤ δ := by
  obtain ⟨J,hJ,hI,hs⟩ := h
  have bound : MapsTo (mismatch F m n) J (Iic δ) := by
    intro t ht
    obtain ⟨G,H,g,h',he⟩ := hs t ht
    exact (p.compare_readings hm hn g (mem_singleton m) h' (mem_singleton n)
      (hi (hJ ht))).trans_le he
  intro t ht
  have cont := (p.positive_error hm hn c t (hi ht)).mono (hJ.trans hi)
  have he := cont.mem_closure (hI ht) bound
  rw [isClosed_Iic.closure_eq] at he
  exact he

theorem sampled_rates (c : ClassicalFacts Y) (p : Paper F)
    (hs : S ⊆ differentiableMedia) (h : UniformRates S s r q) :
    SampledRates S s r q := by
  have phys (m) (hm : m ∈ S) : ForwardProblem {m} F :=
    fun _ hu => p.physical _ ((singleton_subset_iff.mpr (hs hm)) hu)
  constructor
  · intro k K₀ hk hk₀
    obtain ⟨C,hC,hb⟩ := h.pointwise.1 k K₀ hk hk₀
    refine ⟨C,hC,?_⟩
    intro m hm n hn K δ hK hδ samp
    exact hb m hm n hn F F (phys m hm) (phys n hn) K δ hK hδ
      (samp.extend c p (hs hm) (hs hn) (fun _ ht => hk.trans_le ht.1))
  intro k K₀ α hk hk₀ ha hb
  obtain ⟨σ,C,hσ,hC,est⟩ := h.pointwise.2 k K₀ α hk hk₀ ha hb
  refine ⟨σ,C,hσ,hC,?_⟩
  intro m hm n hn K κ δ hK hlo hhi hδ samp
  exact est m hm n hn F F (phys m hm) (phys n hn) K κ δ hK hlo hhi hδ
    (samp.extend c p (hs hm) (hs hn) (fun _ ht => hk.trans_le (hlo.trans ht.1)))

def BothSamples := ∀ S : Set Medium,
    (FamilyHypotheses S FullC11 → SampledRates S 2 (4/5) 2) ∧
    (FamilyHypotheses S PlaneH52 → SampledRates S (5/2) (3/4) (3/2))

theorem both_samples (c : ClassicalFacts Y) (p : Paper F) (h : PhysicalStability) :
    BothSamples := by
  intro S
  constructor
  · intro hp
    refine sampled_rates c p ?_ ((h S).1 hp)
    obtain ⟨a,b,M,ha,hM,hb,hn,reg⟩ := hp
    exact fun m hm => (reg m hm).1
  intro hp
  refine sampled_rates c p ?_ ((h S).2 hp)
  obtain ⟨a,b,M,ha,hM,hb,hn,reg⟩ := hp
  have paper := (p.nontrapping S a b M ha hb (escapes_of_limits hb hn) hM).2
    (fun m hm => (prior_h52 hM).mpr (reg m hm))
  obtain ⟨_,_,_,_,_,hd,_⟩ := paper.geometry
  exact fun m hm => (hd m hm).1

#print axioms both_samples
end Helmholtz.Main
end
