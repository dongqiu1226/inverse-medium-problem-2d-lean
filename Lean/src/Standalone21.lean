import Map21
import CommonScale21
import LimitRays21
import RawModuli

/-! Theorem 1.1 and Proposition 4.1 with the inputs of Sections 2–4 alone.
Choose the frequency independently of the two physical representatives. -/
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

def CommonMaximum (F : Forward) :=
  ∀ m ∈ differentiableMedia, ∀ n ∈ differentiableMedia,
  ∀ I : Set ℝ, IsCompact I → I.Nonempty → I ⊆ Ioi 0 →
    ∃ t ∈ I, ∀ G H : Forward, ForwardProblem {m} G → ForwardProblem {n} H →
      observedError G H m n t = mismatch F m n t ∧
      IsGreatest (observedError G H m n '' I) (mismatch F m n t) ∧
      maximum (observedError G H m n) I = mismatch F m n t

theorem common_maximum {F : Forward} {Y : Radial.Profile}
    (c : ClassicalFacts Y) (hf : ForwardProblem differentiableMedia F) :
    CommonMaximum F := by
  intro m hm n hn I hc hi hp
  have cont : ContinuousOn (mismatch F m n) I :=
    ((forward_continuous c hf hm hm).sub (forward_continuous c hf hn hn)).norm.mono hp
  obtain ⟨t,ht,top⟩ := hc.exists_isMaxOn hi cont
  refine ⟨t,ht,?_⟩
  intro G H g h
  have same (k : ℝ) (hk : k ∈ I) : observedError G H m n k = mismatch F m n k := by
    rw [observedError,mismatch,reading_unique c hf hm hm g k (hp hk),
      reading_unique c hf hn hn h k (hp hk)]
  have greatest : IsGreatest (observedError G H m n '' I) (mismatch F m n t) := by
    refine ⟨⟨t,ht,same t ht⟩,?_⟩
    rintro _ ⟨k,hk,rfl⟩
    exact (same k hk).trans_le (top hk)
  exact ⟨same t ht,greatest,greatest.csSup_eq⟩

def PointwiseRates (S : Set Medium) (s r q : ℝ) :=
  (∀ k K₀ : ℝ, 0 < k → k < K₀ →
    ∃ C > (0:ℝ), ∀ m ∈ S, ∀ n ∈ S, ∀ G H : Forward,
    ForwardProblem {m} G → ForwardProblem {n} H →
    ∀ K δ : ℝ, K₀ ≤ K → 0 < δ → (∀ t ∈ Icc k K, observedError G H m n t ≤ δ) →
      distance 2 m.n n.n ≤ C * (δ + radius K δ ^ (-s)) ∧
      distance ∞ m.n n.n ≤ C * (δ ^ r + radius K δ ^ (-q))) ∧
  (∀ k K₀ α : ℝ, 0 < k → k < K₀ → 0 < α → α < 1 →
    ∃ σ C : ℝ, 0 < σ ∧ 0 < C ∧ ∀ m ∈ S, ∀ n ∈ S, ∀ G H : Forward,
    ForwardProblem {m} G → ForwardProblem {n} H →
    ∀ K κ δ : ℝ, K₀ ≤ K → k ≤ κ → κ ≤ α*K → 0 < δ →
      (∀ t ∈ Icc κ K, observedError G H m n t ≤ δ) →
      distance 2 m.n n.n ≤ C * (penalty σ κ k δ + radius K δ ^ (-s)) ∧
      distance ∞ m.n n.n ≤ C * (penalty σ κ k δ ^ r + radius K δ ^ (-q)))

theorem UniformRates.pointwise {S : Set Medium} {s r q : ℝ} (h : UniformRates S s r q) :
    PointwiseRates S s r q := by
  constructor
  · intro k K₀ hk hk₀
    obtain ⟨C,hC,bound⟩ := h.fixed k K₀ hk hk₀
    refine ⟨C,hC,?_⟩
    intro m hm n hn G H g f K δ hK hδ hmeas
    rw [distance_two,distance_top]
    apply bound m hm n hn G H g f K δ hK hδ
    apply csSup_le ((nonempty_Icc.mpr (hk₀.le.trans hK)).image _)
    rintro _ ⟨t,ht,rfl⟩
    exact hmeas t ht
  intro k K₀ α hk hk₀ ha hb
  obtain ⟨σ,C,hσ,hC,bound⟩ := h.moving k K₀ α hk hk₀ ha hb
  refine ⟨σ,C,hσ,hC,?_⟩
  intro m hm n hn G H g f K κ δ hK hlo hhi hδ hmeas
  rw [distance_two,distance_top]
  apply bound m hm n hn G H g f K κ δ hK hlo hhi hδ
  have edge := hhi.trans (mul_lt_of_lt_one_left ((hk.trans hk₀).trans_le hK) hb).le
  apply csSup_le ((nonempty_Icc.mpr edge).image _)
  rintro _ ⟨t,ht,rfl⟩
  exact hmeas t ht

theorem theorem_1_1_direct {Y : Radial.Profile} {R : Quantizer}
    (shortening : SurfaceTheorem) (tube : SignedCollar) (composition : SmoothComposition)
    (c : ClassicalFacts Y) {r j : ℕ} (hG : SimpleGreen)
    (hR : WeakFourier R r) (ht : BinaryTaylor R j) (g : TestGarding)
    (speed : Terminal.FiniteSpeed) (lap : FreeLAP Y) (spec : PositiveSpectralTheorem)
    (hankel : ∃ V, HankelProfile 1 (Y 0) V) (poisson : B8.PoissonRegularity)
    (H : LaplaceInterior) (L : LocalEmbedding) :
    ∃ (F : Forward) (Q : Quantizer), ForwardProblem differentiableMedia F ∧
      Fixed.Left Q ∧ WeakFourier Q r ∧ CommonMaximum F ∧ MeasuredFamilies Y F Q ∧
      IncreasingStability F ∧ PhysicalStability ∧ Block41.Proposition41 ∧
      (∀ S : Set Medium,
        (FamilyHypotheses S FullC11 → PointwiseRates S 2 (4/5) 2) ∧
        (FamilyHypotheses S PlaneH52 → PointwiseRates S (5/2) (3/4) (3/2))) ∧
      ∀ (A : Set Medium) (l u M : ℝ), 0 < l →
        (∀ n ∈ A, ∀ x, l ≤ n.n x ∧ n.n x ≤ u) →
        (∀ m ∈ limits A l u, Helmholtz.Concentration.Shortening.Rounding.Coarse.Nontrapping m) →
        0 ≤ M → ((∀ n ∈ A, RealC11 M n) ∨ (∀ n ∈ A, PlaneH52 M n)) →
        Arc.JointLimits A (limits A l u) Arc.stencilLaw ∧ Evaluation.CommonScale A Arc.stencilLaw Q := by
  obtain ⟨F,hF,_⟩ := one_map (B8.fixed_from_poisson c poisson)
    (Helmholtz.Instability.P1HS.Cone.Source.exterior_proved c) c
  obtain ⟨Q,lq,left,hQ⟩ := realize_left hR
  have rules := physical_rules hG.scalar lq left hQ (hQ.transfer hR ht) (g.positive left)
  have joint := measured_families shortening tube composition c left rules speed lap spec hankel H L hF
  obtain ⟨stable,block⟩ := joint.all.stability
  refine ⟨F,Q,hF,left,hQ,common_maximum c hF,joint,joint.increasing,stable,block,?_,?_⟩
  · exact fun S => ⟨fun h => ((stable S).1 h).pointwise,fun h => ((stable S).2 h).pointwise⟩
  intro A l u M hl hu hn hM hp
  have hh := (joint A l u M hl hu hn hM hp).2 ∅ isCompact_empty (by simp)
  exact ⟨hh.limit_rays,hh.common_scale left⟩

#print axioms theorem_1_1_direct
#check theorem_1_1_direct
end Helmholtz.Main
end
