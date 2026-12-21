import A8FullFrequency
import FinishCrossEarlyClosure

/-! Finiteness of the untruncated measurement supremum. The constant is
uniform in both media, both the chosen representative and the frequency. -/
noncomputable section
namespace Helmholtz.Main.PlaneTest
open Set MeasureTheory
open Helmholtz.Data (Medium Forward mismatch)
open Helmholtz.HourD
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.Nontrapping.PhysicalPrior (C11 Sobolev)
open Helmholtz.Nontrapping.ShellGain.Arc (law_unit)

variable {H : Radial.Profile} {S : Set Medium} {a b M k₀ : ℝ}

theorem uniform_mixed (o : CoreOptics) (c : ClassicalFacts H) (hj : BesselNormalization H)
    (ha : 0 < a) (hb : ∀ u ∈ S, ∀ x, a ≤ u.n x ∧ u.n x ≤ b)
    (hM : 0 ≤ M) (hp : ∀ u ∈ S, C11 M u ∨ Sobolev (5/2) M u)
    (he : Escapes S) (hk₀ : 0 < k₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T ⊆ S, ∀ F : Forward, ForwardProblem T F →
      ∀ p ∈ T, ∀ q ∈ T, ∀ k ≥ k₀, mismatch F p q k ≤ B := by
  obtain ⟨hi,_,_,L,_,all⟩ :=
    SectionTwo.lemma_2_2_family o c hj law_unit ha hb hM hp he
  obtain ⟨D,hd,bd⟩ := all 2 (by norm_num)
  obtain ⟨C,_,hc⟩ := bd k₀ hk₀
  obtain ⟨_,_,reg,_⟩ := SectionTwo.joint_modulus o hM hp
  refine uniform_of_cuts c ha hd hc hk₀ (fun _ h => Or.inl (hi h)) ?_
  intro p h
  exact ⟨reg _ h,fun x => (hb p h x).1,fun x hx => p.exterior x (by linarith)⟩


/-- This is definitionally FiniteData in FinishARates. Its proof
depends on the direct problem and the physical priors alone. -/
theorem mixed_finite (o : CoreOptics) (c : ClassicalFacts H) (hj : BesselNormalization H)
    (ha : 0 < a) (hb : ∀ u ∈ S, ∀ x, a ≤ u.n x ∧ u.n x ≤ b)
    (hM : 0 ≤ M) (hp : ∀ u ∈ S, C11 M u ∨ Sobolev (5/2) M u)
    (he : Escapes S) {F : Forward} (hf : ForwardProblem S F) :
    ∀ k, 0 < k → ∀ p ∈ S, ∀ q ∈ S, BddAbove (mismatch F p q '' Ici k) := by
  intro k hk p hp' q hq'
  obtain ⟨B,_,bound⟩ := uniform_mixed o c hj ha hb hM hp he hk
  refine ⟨B,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact bound S (Subset.refl S) F hf p hp' q hq' t ht

#print axioms uniform_mixed
#print axioms mixed_finite
end Helmholtz.Main.PlaneTest
end
