import PaperNorms
/- Direct coefficient form of Theorem 1.2. Specialize the comparison
argument from FinishCrossBothCosts to uniqueness on singleton priors.
No sphere, critical-family or SectionOne hypothesis. -/
noncomputable section
open Set Filter MeasureTheory
open Helmholtz.Simple.Diff.Regularization (regular_inclusion)
open Helmholtz.Main.WindowAudit (singleAndMean sharp raw_upper)
open Helmholtz.Simple.Diff.LowerAudit.Coefficients (physical_moduli)
namespace Helmholtz.Instability.P1HS.Cone
open Set Helmholtz.Data Helmholtz.HourD
open Helmholtz.Simple.Diff.Regularization
open Helmholtz.Simple.Diff.LowerAudit
open Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Concentration.Shortening.Rounding.Evolution (SurfaceTheorem SignedCollar)
open Helmholtz.Concentration.Shortening.Rounding.Trace (SmoothComposition)
open Helmholtz.Paper.Window (HankelProfile)
open Helmholtz.Nontrapping.ShellGain.Arc.Flat (MultiplicativeTrace)
open Helmholtz.Main
set_option maxHeartbeats 5200000
set_option synthInstance.maxSize 4096

theorem theorem_1_2_coefficient_rates {H : Radial.Profile}
    (shortening : SurfaceTheorem) (tube : SignedCollar) (composition : SmoothComposition)
    (c : ClassicalFacts H) (hankel : ∃ V, HankelProfile 1 (H 0) V)
    (poisson : HourD.B8.PoissonRegularity)
    (expvol : ExpB8.ExponentialVolume) (fixedJacobi : VariationB8.FixedTimeJacobi)
    (direct : SantaloB8.DirectSantalo) (trace : MultiplicativeTrace) :
    ∃ F : Forward, Acoustic.ForwardProblem differentiableMedia F ∧
      singleAndMean ∧ sharp := by
  obtain ⟨F,phys,unique,_,simple,prior⟩ :=
    theorem_1_2_physical shortening tube composition c hankel poisson expvol fixedJacobi direct trace
  refine ⟨F,phys,raw_upper ?_,physical_moduli c prior⟩
  dsimp only [IndependentCosts]
  intro l β hb hv hm S hS hs
  obtain ⟨M,hM,h⟩ := hS
  obtain ⟨⟨C,hC,est⟩,uniq,_⟩ := (simple l β hb hv hm).1 S M hM h hs
  have hl : 1 ≤ l := by exact_mod_cast (by linarith : (1:ℝ) ≤ (l:ℝ))
  have hd := regular_inclusion hl h
  refine ⟨C,hC,?_⟩
  intro K hK u hu v hv' G H g t
  have hi : (0:ℝ) < K := by linarith
  have eq (k) (hk : k ∈ Data.band K) :
      mismatch F u v k = observedError G H u v k := by
    have hpos : 0 < k := (half_pos hi).trans_le hk.1
    have eg := unique {u} (singleton_subset_iff.mpr (hd hu)) G g u (mem_singleton u) k hpos
    have eh := unique {v} (singleton_subset_iff.mpr (hd hv')) H t v (mem_singleton v) k hpos
    rw [mismatch,observedError,eg,eh]
  have av : Data.mean (mismatch F u v) K = Data.mean (observedError G H u v) K := by
    unfold Data.mean
    apply congrArg (2/K * ·)
    exact setIntegral_congr_fun measurableSet_Icc eq
  have ha := forward_continuous c g (mem_singleton u) (hd hu)
  have hb' := forward_continuous c t (mem_singleton v) (hd hv')
  have hc : ContinuousOn (observedError G H u v) (Data.band K) :=
    (ha.sub hb').norm.mono (fun _ hk => (half_pos hi).trans_le hk.1)
  obtain ⟨one,avg⟩ := est K hK u hu v hv'
  refine ⟨hc.integrableOn_compact isCompact_Icc,?_,?_,?_⟩
  · intro k hk
    rw [← eq k hk]
    exact one k hk
  · intro δ hp hδ
    exact avg δ hp (av.trans_le hδ)
  intro hzero
  exact uniq K hK u hu v hv' (av.trans hzero).le


#print axioms theorem_1_2_coefficient_rates
#check theorem_1_2_coefficient_rates
end Helmholtz.Instability.P1HS.Cone
end
