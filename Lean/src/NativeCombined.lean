import ClockHigh
import FinishB1Optics
import NativeClip
import FinishB1Section
import B8Fresnel
import TwoOrdersFromProfile
import PeanoGlobal
import TraceMain

noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set
open Helmholtz.Data (Medium)
open Helmholtz.HourD (ClassicalFacts)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.Diff.Smoothing (SmoothBound)
open Helmholtz.Paper.WKB
open Helmholtz.Concentration.Shortening.Rounding.Coarse (LinearPeano)
open Helmholtz.Simple.Upper.Uniform (high_remainders low_remainders RealCoefficients real_coefficients
  Remainders ActualRemainder)
open Defect Defect.Cone
open scoped Real ContDiff
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {S : Set Medium} {hs : SimpleFamily S} {H : Radial.Profile}
    {γ A β ε : ℝ} {l : ℕ}

/-- A common point-source kernel for the interior, separated trace, and clock.
The two frequency intervals are matched by increasing only the constants. -/
theorem native52_and_clock (d : Collar hs γ) (hne : S.Nonempty)
    (hf : SmoothBound S A) (hp : LinearPeano) (hj : JacobiSignFormula)
    (hw : PolarJacobiFormula) (hl : SantaloIdentity) (hn : NormalVariationFormula)
    (hD : DiskFacts) (c : ClassicalFacts H) (h₂ : TwoOrders H) (hg : Helmholtz.HourD.Geometry S)
    (hr : S ⊆ Diff.regular l β ε) (hb : 0 < β) (hu : β ≤ 1) (hm : 5 ≤ (l:ℝ)+β) :
    RealCoefficients d ∧
    ∃ (o : Observation) (C B : ℝ), o.green = chosenGreenE c h₂ ∧
      0 < C ∧ 0 < B ∧ Expansion54 (reference d) S ((l:ℝ)+β) o 1 ∧
      ∀ n ∈ S, ∀ k : ℝ, 1 ≤ k → ActualRemainder d o C B n k := by
  have h := real_coefficients d hne hf
  obtain ⟨q,K,C,B,_,hC,hB,hh⟩ := high_remainders d hne hf hp hj hn hw hl c h₂ hg
    (Shell.symbol_of_two_orders_b8 c.relations h₂) hD
  obtain ⟨C',B',hC',_,hlo⟩ := low_remainders d h c h₂ hg q K
  have hrem : ∀ n ∈ S, ∀ k : ℝ, 1 ≤ k →
      Remainders d (canonicalObservationE c h₂ q) (max C C') (max B B') n k := by
    intro n hmem k hk
    have h₀ := zero_lt_one.trans_le hk
    rcases le_total K k with hK|hK
    · exact (hh n hmem k hK).grow h₀ hC.le (le_max_left _ _) (le_max_left _ _)
    exact (hlo n hmem k hk hK).grow h₀ hC'.le (le_max_right _ _) (le_max_right _ _)
  obtain ⟨o,ho,hclock⟩ := expansion54_from_bound d hne hf c h₂ hg hr hb hu hm
    q 1 (max C C') (max B B') hrem
  refine ⟨h,o,max C C',max B B',ho,hC.trans_le (le_max_left _ _),
    hB.trans_le (le_max_left _ _),hclock,?_⟩
  intro n hmem k hk
  have hwave := (hrem n hmem k hk).actual h hmem hk
  unfold ActualRemainder Uniform.exactRemainder
  rw [ho]
  exact hwave

#print axioms native52_and_clock
end Helmholtz.Simple.Upper.Incoming.Boundary
end

noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set Metric MeasureTheory
open Helmholtz.Data (Medium Plane Forward)
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.HourD (ClassicalFacts BesselNormalization)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.Diff.Smoothing (SmoothBound)
open Helmholtz.Simple.Upper.Uniform (ActualRemainder RealCoefficients)
open Helmholtz.Simple.OpticalComparison (period)
open Helmholtz.Concentration.Shortening.Rounding.Coarse (LinearPeano)
open Helmholtz.Paper.WKB (TwoOrders)
open Helmholtz.Optimality.AngularParity.Disk.Wide (PhysicalSynthesis lemma_5_1)
open Defect.Cone
open scoped Real ContDiff
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {S : Set Medium} {hs : SimpleFamily S} {H : Radial.Profile}
    {γ A β ε : ℝ} {l : ℕ}

theorem native_five_one_to_four (d : Collar hs γ) (hne : S.Nonempty)
    (hf : SmoothBound S A) (hp : LinearPeano) (hj : JacobiSignFormula)
    (hw : PolarJacobiFormula) (hl : SantaloIdentity) (hn : NormalVariationFormula)
    (hD : DiskFacts) (c : ClassicalFacts H) (hj₀ : BesselNormalization H)
    (h₂ : TwoOrders H) (hg : Helmholtz.HourD.Geometry S)
    (hr : S ⊆ Diff.regular l β ε) (hb : 0 < β) (hu : β ≤ 1) (hm : 5 ≤ (l:ℝ)+β) :
    RealCoefficients d ∧
    ∃ (o : Observation) (C B : ℝ), o.green = chosenGreenE c h₂ ∧
      0 < C ∧ 0 < B ∧
      (∀ n ∈ S, ∀ k : ℝ, 1 ≤ k → ActualRemainder d o C B n k) ∧
      (∀ n ∈ S, ∀ m ∈ S,
        2*π*(∫ x in ball (0:Plane) (reference d).b, (Real.sqrt (n.n x)-Real.sqrt (m.n x))^2) ≤
        PhaseLift.energy (period (reference d).b) (PhaseLift.tangent (timeGap (reference d) n m))) ∧
      ∀ G : Forward, ForwardProblem S G →
        PhysicalSynthesis (reference d) o S G ∧
        NativeClippingAt (reference d) S G ((l:ℝ)+β) := by
  obtain ⟨h,o,C,B,ho,hC,hB,expansion,remainder⟩ :=
    native52_and_clock d hne hf hp hj hw hl hn hD c h₂ hg hr hb hu hm
  refine ⟨h,o,C,B,ho,hC,hB,remainder,fun _ ha _ hb' => d.rigidity_area hl ha hb',?_⟩
  intro G hG
  have physical := lemma_5_1 c hj₀ h₂ (reference d) hG hg o
  have heq : canonicalObservationE c h₂ o = o := by
    unfold canonicalObservationE
    rw [← ho]
  change PhysicalSynthesis (reference d) (canonicalObservationE c h₂ o) S G at physical
  rw [heq] at physical
  obtain ⟨hρ,he,hreg,htrace⟩ := expansion
  have hwidth : o.ρ ≤ γ := by change o.ρ ≤ 1+γ-1 at hρ; linarith
  exact ⟨physical,clip_of_expansion d (s:=reference d) (o:=o) rfl hl physical rfl hwidth
    hm he hreg htrace⟩

#print axioms native_five_one_to_four
end Helmholtz.Simple.Upper.Incoming.Boundary
end

noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open MeasureTheory Set Metric
open Helmholtz.Data
open Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness Helmholtz.Interfaces.RayForms
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.HourD (ClassicalFacts BesselNormalization)
open Helmholtz.Simple.Diff.Smoothing (SmoothBound)
open Helmholtz.Simple.Upper.Uniform (valid_stationary layout lemma_5_6 lemma_5_7)
open Helmholtz.Simple.FiniteMorse.RealArc.GaussianB8 (fresnel_limit)
open Helmholtz.Paper.Window (HankelProfile)
open Helmholtz.Nontrapping.ShellGain.Arc.Flat (MultiplicativeTrace disk_facts)
open Helmholtz.Main.HankelJets (two_orders)
open Helmholtz.Concentration.Shortening.Rounding.Coarse.Peano (linearPeano)
open scoped Real ContDiff
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {S : Set Medium} {hs : SimpleFamily S} {H : Radial.Profile}
    {γ A β ε : ℝ} {l : ℕ}

/-- Fix the same instrument before choosing a realization of the far field. -/
theorem native_seven (d : Collar hs γ) (hne : S.Nonempty)
    (hf : SmoothBound S A) (hj : JacobiSignFormula) (hw : PolarJacobiFormula)
    (hl : SantaloIdentity) (hn : NormalVariationFormula)
    (c : ClassicalFacts H) (hj₀ : BesselNormalization H)
    (a : ∃ F, HankelProfile 1 (H 0) F) (trace : MultiplicativeTrace) (hg : Helmholtz.HourD.Geometry S)
    (hr : S ⊆ Diff.regular l β ε) (hb : 0 < β) (hu : β ≤ 1) (hm : 5 ≤ (l:ℝ)+β) :
    ∃ (s : Survey) (o : Observation), o.green = chosenGreenE c (Helmholtz.Main.HankelJets.two_orders c.relations c.hankel (Classical.choose_spec a)) ∧
      ∀ G : Forward, ForwardProblem S G → GeometricSurvey d s o G ((l:ℝ)+β) := by
  obtain ⟨h,o,C,B,ho,hC,hB,hrm,hrig,hpair⟩ := native_five_one_to_four d hne hf
    linearPeano hj hw hl hn (disk_facts c.poisson trace) c hj₀
    (Helmholtz.Main.HankelJets.two_orders c.relations c.hankel (Classical.choose_spec a)) hg hr hb hu hm
  obtain ⟨u,M,δ,h₁,hδ,hv⟩ := valid_stationary d hne hf linearPeano hj hn hw hl fresnel_limit
  let s := (instrument γ u M d.pos h₁).withPatch δ hδ
  have hT := lemma_5_5_at_collar linearPeano hj hw hl d hne
  refine ⟨s,o,ho,?_⟩
  intro G hG
  obtain ⟨hphys,hclip⟩ := hpair G hG
  have hq : CommonCircle d o G := by
    refine ⟨(reference d).hd.trans (reference d).hb,mul_pos (by norm_num) (layout d).small,
      hphys,h,C,B,hC,hB,?_⟩
    intro n hmem
    exact ⟨d.short_twice n,hrm n hmem,hrig n hmem⟩
  exact {
    radius := rfl
    interior := rfl
    model := rfl
    jacobi := rfl
    correction := rfl
    cosine := rfl
    endpoint := rfl
    center := rfl
    entry := rfl
    lens := d.common_lens (s:=s) hne hj rfl rfl
    common := hq
    synthesis := hphys
    clipping := hclip
    transform := hT
    valid := hv
    arcs := lemma_5_6 hv
    tests := lemma_5_7 hv }

#print axioms native_seven
end Helmholtz.Simple.Upper.Incoming.Boundary
end

