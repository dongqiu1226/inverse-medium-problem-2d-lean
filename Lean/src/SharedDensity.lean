import PhysicalReadings
import FamilyKernels
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Direct.Comparison Helmholtz.Direct.Interpolation
open Helmholtz.Paper.SmoothRows (cutResolvent)
open Helmholtz.WaveWindow.Control (Eligible CutTotal)
open Helmholtz.HourD Helmholtz.WFA2
open Helmholtz.Nontrapping.PhysicalPrior (C11 Sobolev)
open Helmholtz.Nontrapping.ShellGain.Arc (stencilLaw law_unit)
open Helmholtz.Nontrapping (mediumProfile negativeNorm)
open Helmholtz.Continuation (FourierBallBound halfBall bandMean)
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Data (mismatch)
open Helmholtz2D.Radius (radius)
namespace Helmholtz.Main

variable {Y : Profile} {S : Set Data.Medium} {a b M K₀ α : ℝ}

namespace SectionThree
open Helmholtz.Concentration.Shortening.Rounding.Evolution (SurfaceTheorem SignedCollar)
open Helmholtz.Concentration.Shortening.Rounding.Trace (SmoothComposition)




theorem simultaneous_density (shortening : SurfaceTheorem) (tube : SignedCollar)
    (composition : SmoothComposition) (c : ClassicalFacts Y)
    (ha : 0 < a) (hb : ∀ u ∈ S, ∀ x, a ≤ u.n x ∧ u.n x ≤ b)
    (hM : 0 ≤ M) (hp : ∀ u ∈ S, FullC11 M u ∨ PlaneH52 M u)
    (hn : ∀ m ∈ limits S a b, Helmholtz.Concentration.Shortening.Rounding.Coarse.Nontrapping m) :
    ∃ D T : ℝ, 0 < D ∧ 0 < T ∧ FullLift (limits S a b) D T ∧
      ∀ α K₀ : ℝ, 0 < α → α < 1 → 0 < K₀ →
        SeparateBand S α K₀ ∧ ∃ B d : ℝ, 0 < B ∧ 0 < d ∧
        ∀ K : ℝ, K₀ ≤ K → ∀ N : ℕ, 1 ≤ N → 16*K ≤ (N:ℝ) →
        ∀ k ∈ Icc (α*K) K, ∀ n ∈ S,
        ∀ (z : Direct.Comparison.Field) (V : ℂ → Direct.Comparison.Field),
          EntireFamily n.n z D T V →
        ∃ g : CircleL2, ‖g‖ ≤ B*Real.exp (B*penalty K N)*diskNorm 7 z ∧
          ∀ (R' : Operators) (U : Set Medium) (L : ℝ), PhysicalCuts R' U L →
          n.n ∈ U → 17/16 < L →
          WeakTwo (17/16) (V k-(R'.V n.n k g : Data.Plane → ℂ))
            (B*Real.exp (-d*(N:ℝ))*diskNorm 7 z) := by
  obtain ⟨H,R,D,T,_,hD,hT,hR,_,hL,allBands⟩ :=
    physical_readings shortening tube composition c ha hb hM hp hn
  have o : CoreOptics :=
    ⟨Helmholtz.Concentration.Shortening.Rounding.Coarse.Peano.linearPeano,
      shortening,tube,composition⟩
  have prior : ∀ u ∈ S, C11 M u ∨ Sobolev (5/2) M u := fun u hu =>
    (hp u hu).imp (fun p => (prior_c11 hM).mpr p.to_prior) (prior_h52 hM).mpr
  obtain ⟨_,_,reg,_⟩ := SectionTwo.joint_modulus o hM prior
  have hi := (SectionTwo.lemma_2_1_family o ha hb hM prior).1
  have sub : media S ⊆ SectionTwo.enlarged (limits S a b) stencilLaw H :=
    fun _ h => Or.inl (hi h)
  refine ⟨D,T,hD,hT,hL,?_⟩
  intro α K₀ hα hu hk₀
  obtain ⟨bands,sep⟩ := allBands α K₀ hα hu hk₀
  obtain ⟨B,d,hB,hd,h⟩ := bands R _ 8 hR sub (by norm_num)
  refine ⟨sep,B,d,hB,hd,?_⟩
  intro K hK N hN hN' k hk n hn' z V hv
  obtain ⟨g,hg,ht⟩ := h K hK N hN hN' k hk n hn' z V hv
  refine ⟨g,hg,?_⟩
  intro R' U L hr hm hL'
  have hpos := (mul_pos hα (hk₀.trans_le hK)).trans_le hk.1
  have hu' := sub (show n.n ∈ media S from ⟨n,hn',rfl⟩)
  have he : Eligible a n.n :=
    ⟨reg n hn',fun x => (hb n hn' x).1,fun x hx => n.exterior x (by linarith)⟩
  have eq := total_unique c.unique ha he hpos (hR.total n.n hu' k hpos)
    (hr.total n.n hm k hpos) g
  apply ht.change
  filter_upwards [cut_agrees (hR.cut n.n hu' k hpos) (by norm_num : (17:ℝ)/16 < 8) g,
    cut_agrees (hr.cut n.n hm k hpos) hL' g] with x hx hy hx'
  rw [Pi.sub_apply,Pi.sub_apply,hx hx'.le,hy hx'.le,eq]

#print axioms simultaneous_density
end SectionThree
end Helmholtz.Main
end
