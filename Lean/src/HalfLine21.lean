import SampledRates21

/-! Allow the physical representatives to be chosen separately at each
sample. Equality of suprema on a dense set also holds on a half-line. -/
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


def SampleValues (m n : Medium) (J : Set ℝ) (e : ℝ → ℝ) :=
  ∀ t ∈ J, ∃ G H : Forward, ForwardProblem {m} G ∧ ForwardProblem {n} H ∧
    e t = observedError G H m n t

def SampleLimits (S : Set Medium) (r : ℝ) :=
  (∀ k : ℝ, 0 < k → ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ m ∈ S, ∀ n ∈ S, ∀ J : Set ℝ, J ⊆ Ici k → Ici k ⊆ closure J →
    ∀ e : ℝ → ℝ, SampleValues m n J e → BddAbove (e '' J) ∧
      distance 2 m.n n.n ≤ C * maximum e J ∧
      distance ∞ m.n n.n ≤ D * maximum e J ^ r) ∧
  ∀ x y : ℝ, 0 ≤ x → x < y → ∀ m ∈ S, ∀ n ∈ S,
    SampleBound m n (Ioo x y) 0 → m = n

variable {Y : Radial.Profile} {F : Forward} {S : Set Medium} {s r q : ℝ}

theorem same_half_line (c : ClassicalFacts Y) (p : Paper F)
    {m n : Medium} (hm : m ∈ differentiableMedia) (hn : n ∈ differentiableMedia)
    {k : ℝ} (hk : 0 < k) {J : Set ℝ} (hj : J ⊆ Ici k) (hd : Ici k ⊆ closure J)
    {e : ℝ → ℝ} (he : SampleValues m n J e)
    (hb : BddAbove (observedError F F m n '' Ici k)) :
    BddAbove (e '' J) ∧ maximum (observedError F F m n) (Ici k) = maximum e J := by
  have sub : e '' J ⊆ observedError F F m n '' Ici k := by
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨G,H,g,h,f⟩ := he t ht
    exact ⟨t,hj ht,(p.compare_readings hm hn g (mem_singleton m) h (mem_singleton n)
      (hk.trans_le (hj ht))).trans f.symm⟩
  have bound := hb.mono sub
  have ne : J.Nonempty := by
    by_contra h
    have h' := hd (show k ∈ Ici k by simp)
    rw [not_nonempty_iff_eq_empty.mp h,closure_empty] at h'
    exact h'
  refine ⟨bound,le_antisymm ?_ (csSup_le_csSup hb (ne.image _) sub)⟩
  have sample : SampleBound m n (Ici k) (maximum e J) := by
    refine ⟨J,hj,hd,?_⟩
    intro t ht
    obtain ⟨G,H,g,h,f⟩ := he t ht
    exact ⟨G,H,g,h,f.symm.trans_le (le_csSup bound (mem_image_of_mem _ ht))⟩
  apply csSup_le (nonempty_Ici.image _)
  rintro _ ⟨t,ht,rfl⟩
  exact sample.extend c p hm hn (fun _ h => hk.trans_le h) t ht

theorem sample_limits (c : ClassicalFacts Y) (p : Paper F)
    (hs : S ⊆ differentiableMedia) (h : UniformRates S s r q) : SampleLimits S r := by
  have phys (m) (hm : m ∈ S) : ForwardProblem {m} F :=
    fun _ hu => p.physical _ ((singleton_subset_iff.mpr (hs hm)) hu)
  constructor
  · intro k hk
    obtain ⟨C,D,hc,hd,hb⟩ := h.full k hk
    refine ⟨C,D,hc,hd,?_⟩
    intro m hm n hn J hj hj' e he
    obtain ⟨hB,h2,hu⟩ := hb m hm n hn F F (phys m hm) (phys n hn)
    obtain ⟨himage,eq⟩ := same_half_line c p (hs hm) (hs hn) hk hj hj' he hB
    rw [distance_two,distance_top,← eq]
    exact ⟨himage,h2,hu⟩
  intro x y hx hy m hm n hn he
  apply h.unique x y hx hy m hm n hn F F (phys m hm) (phys n hn)
  intro t ht
  have zero := he.extend c p (hs hm) (hs hn) (fun _ h => hx.trans_lt h.1) t ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp zero)

def BothLimits := ∀ S : Set Medium,
    (FamilyHypotheses S FullC11 → SampleLimits S (4/5)) ∧
    (FamilyHypotheses S PlaneH52 → SampleLimits S (3/4))

theorem both_limits (c : ClassicalFacts Y) (p : Paper F) (h : PhysicalStability) :
    BothLimits := by
  intro S
  constructor
  · intro hp
    refine sample_limits c p ?_ ((h S).1 hp)
    obtain ⟨a,b,M,ha,hM,hb,hn,reg⟩ := hp
    exact fun m hm => (reg m hm).1
  intro hp
  refine sample_limits c p ?_ ((h S).2 hp)
  obtain ⟨a,b,M,ha,hM,hb,hn,reg⟩ := hp
  have paper := (p.nontrapping S a b M ha hb (escapes_of_limits hb hn) hM).2
    (fun m hm => (prior_h52 hM).mpr (reg m hm))
  obtain ⟨_,_,_,_,_,hd,_⟩ := paper.geometry
  exact fun m hm => (hd m hm).1

#print axioms both_limits
end Helmholtz.Main
end
