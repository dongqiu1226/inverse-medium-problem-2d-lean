import FinishB1Synthesis
import InxKernelHS

/-! Physical synthesis and adjoint composition of Lemma 5.1. Each
column is an actual disk L² class. We first identify that class for
each source angle, then the bounded operator, then its adjoint. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Real
namespace Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Radial Helmholtz.Simple.CircularData Helmholtz.Concentration
open Helmholtz.HourD (ClassicalFacts BesselNormalization Geometry)
open Helmholtz.Data (Medium Forward mismatch energyError)
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Simple.Upper Helmholtz.AngularHS
open Helmholtz.Paper.WKB (TwoOrders)
open Helmholtz.Simple.ContinuousBand (endpoints)
open Helmholtz.Simple.PhaseLift.Single (nearObservation sigSq)
open Helmholtz.Simple.OpticalComparison (period)
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

variable {s : Survey} {o : Observation} {S : Set Medium} {H : Profile}
    {k C M : ℝ} {a b : Medium} {R T : WholeMap} {F : Forward}
    {U V : CircleSpace s.b →L[ℂ] Bulk}

def PhysicalW (s : Survey) (o : Observation) (a : Medium) (k : ℝ)
    (W : CircleSpace s.b →L[ℂ] Bulk) : Prop :=
  ∃ w : ℝ → Bulk, Continuous w ∧
    (∀ t, ∀ᵐ x ∂unitDisk, bulk s o a k x t = w (t/s.b) x) ∧ Synthesizes s.b w W

theorem PhysicalW.columns (h : PhysicalW s o a k U) {v : ℝ → Bulk}
    (hv : ∀ t, ∀ᵐ x ∂unitDisk, bulk s o a k x t = v (t/s.b) x) :
    Synthesizes s.b v U := by
  obtain ⟨w,_,hw,hu⟩ := h
  have hs : 0 < s.b := zero_lt_one.trans (s.hd.trans s.hb)
  have he : w = v := by
    funext t
    apply Lp.ext
    have he := hw (t*s.b)
    have hf := hv (t*s.b)
    rw [mul_div_cancel_right₀ t hs.ne'] at he hf
    filter_upwards [he,hf] with x hx hy
    exact hx.symm.trans hy
  exact he ▸ hu

theorem PhysicalW.unique (h : PhysicalW s o a k U) (g : PhysicalW s o a k V) :
    U = V := by
  obtain ⟨w,_,hw,hv⟩ := g
  have hu := h.columns hw
  apply ContinuousLinearMap.ext
  intro f
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜:=ℂ)).mp
  rw [inner_sub_right,hu _ f,hv _ f,sub_self]

theorem physical_waves (c : ClassicalFacts H) (hJ : BesselNormalization H)
    (s : Survey) (hm : 0 ≤ M) (hc : 0 ≤ C) :
    ∃ L : ℝ, 0 < L ∧ ∀ (k : ℝ), 1 ≤ k → ∀ (o : Observation),
      pointSourcesE H s o S k → ∀ a ∈ S, MaterialBound M a.n →
      ∀ R, CutAt H a k C R → ∃ W, PhysicalW s o a k W ∧ ‖W‖ ≤ L / Real.sqrt k := by
  have hB := s.hd.trans s.hb
  obtain ⟨L,hL,h⟩ := actual_synthesis c.relations c.nicholson hJ hB zero_lt_one hc hm
  refine ⟨L,hL,?_⟩
  intro k hk o hs a ha hn R hr
  have hk' := zero_lt_one.trans_le hk
  have hB' := zero_lt_one.trans hB
  have hi := inv_lt_one_of_one_lt₀ hB
  have hg := c.graf k s.b hk' hB'
  let p := source c.relations c.nicholson hi hk' hB' (full_geometry hB)
  have hp := source_value c.relations c.nicholson hi hk' hB' (full_geometry hB)
  have hpc : Continuous p :=
    (expanded_source c.relations c.nicholson (by positivity) hi hk' hB' (full_geometry hB) hg).1
  obtain ⟨W,hW,hw⟩ := h k hk hg a.n hn (compress R) hr.volume
    ((compress_contract R).trans hr.norm)
  exact ⟨W,⟨_,Wcol_cont k (Helmholtz.Optimality.AngularParity.Disk.Wide.correction k (compress R) (multiply hm hn)) hpc,
    physical_column hm hn hk' hr.cut hs ha hp,hW⟩,hw⟩

theorem PhysicalW.star (c : ClassicalFacts H) (hm : 0 ≤ M) (hk : 1 ≤ k)
    (hs : pointSourcesE H s o S k) (ha : a ∈ S) (hb : b ∈ S)
    (hn : MaterialBound M a.n) (ht : MaterialBound M b.n)
    (hr : CutAt H a k C R) (hq : CutAt H b k C T)
    (hu : PhysicalW s o a k U) (hv : PhysicalW s o b k V) :
    let Z := sandwiched U (contrastMultiplication hm hn ht) V
    FiniteHS Z ∧ hsNorm Z ≤ starValue s o a b k := by
  have hk' := zero_lt_one.trans_le hk
  have hB := s.hd.trans s.hb
  have hB' := zero_lt_one.trans hB
  have hi := inv_lt_one_of_one_lt₀ hB
  let p := source c.relations c.nicholson hi hk' hB' (full_geometry hB)
  have hp := source_value c.relations c.nicholson hi hk' hB' (full_geometry hB)
  have hpc : Continuous p :=
    (expanded_source c.relations c.nicholson (by positivity) hi hk' hB'
      (full_geometry hB) (c.graf k s.b hk' hB')).1
  have hu' := physical_column hm hn hk' hr.cut hs ha hp
  have hv' := physical_column hm ht hk' hq.cut hs hb hp
  dsimp only
  rw [starValue,cross_from_columns hm hn ht hu' hv']
  exact star_hs hB' hpc (hu.columns hu') (hv.columns hv') (contrastMultiplication hm hn ht)

/-- Synthesis, physical transfer and the adjoint bound for a specified
survey and specified Green kernel. -/
def PhysicalSynthesis (s : Survey) (o : Observation) (S : Set Medium) (F : Forward) : Prop :=
    ∃ L d D : ℝ, 0 < L ∧ 0 < d ∧ 0 < D ∧
      (∀ k : ℝ, 1 ≤ k → ∀ a ∈ S, ∃! W, PhysicalW s o a k W ∧ ‖W‖ ≤ L / Real.sqrt k) ∧
      ∀ N : ℝ, 0 < N → ∃ E : ℝ, 0 < E ∧ ∀ k : ℝ, 1 ≤ k → ∀ a ∈ S, ∀ b ∈ S,
        Integrable (sigSq (nearObservation o.green a s.b k-nearObservation o.green b s.b k))
          (endpoints (period s.b)) ∧
        d*mismatch F a b k ≤ Real.sqrt (observed s o a b k) ∧
        Real.sqrt (observed s o a b k) ≤ D*mismatch F a b k + E*k^(-N)*energyError a b ∧
        ∃ A : MapB, (∀ u : Bulk, ∀ᵐ z ∂unitDisk, A u z = ((a.n z-b.n z : ℝ):ℂ) * u z) ∧
          ∀ U V, PhysicalW s o a k U → PhysicalW s o b k V →
            FiniteHS (sandwiched U A V) ∧
            hsNorm (sandwiched U A V) ≤
              D*k^(-(3:ℝ)/2)*mismatch F a b k + E*k^(-N)*energyError a b

theorem lemma_5_1 (c : ClassicalFacts H) (hJ : BesselNormalization H) (h₂ : TwoOrders H)
    (s : Survey) (hf : ForwardProblem S F) (g : Geometry S) (q : Observation) :
    let o := canonicalObservationE c h₂ q
    PhysicalSynthesis s o S F := by
  let o := canonicalObservationE c h₂ q
  obtain ⟨M,C,hm,hc,h⟩ := all_cuts c g
  have hs (k : ℝ) (hk : 1 ≤ k) : pointSourcesE H s o S k :=
    canonicalSourcesE c h₂ s q (fun a ha => (h a ha).2.1) (zero_lt_one.trans_le hk)
  obtain ⟨L,hL,hW⟩ := physical_waves (S:=S) c hJ s hm hc
  obtain ⟨d,D,hd,hD,hU⟩ := full_modal_transfer c hJ s hf hm hc
  refine ⟨L,d,D,hL,hd,hD,?_,?_⟩
  · intro k hk a ha
    obtain ⟨hn,_,hA⟩ := h a ha
    obtain ⟨R,hr⟩ := hA k hk
    obtain ⟨W,hw,hv⟩ := hW k hk o (hs k hk) a ha hn R hr
    exact ⟨W,⟨hw,hv⟩,fun _ ht => ht.1.unique hw⟩
  intro N hN
  obtain ⟨E,hE,hu⟩ := hU N hN
  refine ⟨E,hE,?_⟩
  intro k hk a ha b hb
  obtain ⟨hn,hda,hA⟩ := h a ha
  obtain ⟨ht,hdb,hB⟩ := h b hb
  obtain ⟨R,hr⟩ := hA k hk
  obtain ⟨T,hq⟩ := hB k hk
  obtain ⟨hl,hv,hz⟩ := hu k hk o (hs k hk) a ha b hb hn ht hda hdb R T hr hq
  refine ⟨trace_integrable c hm hk (hs k hk) ha hb hn ht hr hq,hl,hv,
    contrastMultiplication hm hn ht,contrast_evaluation hm hn ht,?_⟩
  intro U V hw hw'
  obtain ⟨hfin,he⟩ := PhysicalW.star c hm hk (hs k hk) ha hb hn ht hr hq hw hw'
  exact ⟨hfin,he.trans hz⟩

#print axioms PhysicalW.unique
#print axioms PhysicalW.star
#print axioms lemma_5_1
end Helmholtz.Optimality.AngularParity.Disk.Wide
end
