import HourBModal
import HourEGreen

/-! Lemma 5.1 with the physical Green field, the original far-field
data and any positive real decay exponent. The common constants
are selected before the decay exponent and wavenumber. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Real
namespace Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Radial Helmholtz.Simple.CircularData Helmholtz.Concentration
open Helmholtz.HourD (ClassicalFacts BesselNormalization Geometry)
open Helmholtz.Data (Medium Forward mismatch energyError)
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Simple.Upper
open Helmholtz.Simple.ContinuousBand (endpoints box_eq)
open Helmholtz.Simple.PhaseLift.Single (nearObservation sigSq measureCost)
open Helmholtz.Simple.OpticalComparison (period)
open Helmholtz.Instability.PatchChain (continuous_bar)
open Helmholtz.Paper.Stationary (interior)
set_option maxHeartbeats 2800000
variable {s : Survey} {o : Observation} {S : Set Medium} {H : Profile}
  {k C M : ℝ} {a b : Medium} {R T : WholeMap} {F : Forward}

open Helmholtz.Paper.WKB (TwoOrders)
theorem full_modal_transfer (c : ClassicalFacts H) (hJ : BesselNormalization H)
    (s : Survey) (hf : ForwardProblem S F) (hm : 0 ≤ M) (hc : 0 ≤ C) :
    ∃ d D : ℝ, 0 < d ∧ 0 < D ∧ ∀ N : ℝ, 0 < N → ∃ E : ℝ, 0 < E ∧
      ∀ (k : ℝ), 1 ≤ k → ∀ (o : Observation),
      pointSourcesE H s o S k → ∀ a ∈ S, ∀ b ∈ S, MaterialBound M a.n → MaterialBound M b.n →
      ContDiff ℝ 1 a.n → ContDiff ℝ 1 b.n → ∀ R T, CutAt H a k C R → CutAt H b k C T →
      d * mismatch F a b k ≤ Real.sqrt (observed s o a b k) ∧
      Real.sqrt (observed s o a b k) ≤ D*mismatch F a b k + E*k^(-N)*energyError a b ∧
      starValue s o a b k ≤ D*k^(-(3:ℝ)/2)*mismatch F a b k + E*k^(-N)*energyError a b := by
  have hB := s.hd.trans s.hb
  have hB' := zero_lt_one.trans hB
  have hi := inv_lt_one_of_one_lt₀ hB
  obtain ⟨d,D,hd,hD,ht⟩ := transfer_and_star c.relations c.nicholson hJ hB zero_lt_one hc hm
  refine ⟨d,D,hd,hD,?_⟩
  intro N hN
  obtain ⟨E,hE,hu⟩ := ht N hN
  refine ⟨E,hE,?_⟩
  intro k hk o hs a ha b hb hn ht hd hd' R T hr hq
  have hk' := zero_lt_one.trans_le hk
  have hg := c.graf k s.b hk' hB'
  let p := source c.relations c.nicholson hi hk' hB' (full_geometry hB)
  have hp := source_value c.relations c.nicholson hi hk' hB' (full_geometry hB)
  obtain ⟨G,hG⟩ := unit_free c.relations c.nicholson hk'
  have hG' := kernel_reciprocal c.relations c.nicholson hk' hG
  obtain ⟨ha',hx,hA,hy⟩ := density_spec hm hn
  obtain ⟨hz,_,hB₁,hw⟩ := density_spec hm ht
  have he := resolve_kernel hk' hG ha' hA hr.volume
  have hf' := resolve_kernel hk' hG hz hB₁ hq.volume
  have hF := recovered_full hG' (symmetric_multiplier hA) he
  have hP := recovered_full hG' (symmetric_multiplier hB₁) hf'
  obtain ⟨hL,hU,hS⟩ := hu k hk hg _ _ G _ _ _ _ (freeTrace H k s.b) hG hA hB₁ hx
    (recovered_eq he) (recovered_eq hf') hy hw
    (by rw [hF]; exact (compress_contract R).trans hr.norm)
    (by rw [hP]; exact (compress_contract T).trans hq.norm)
  let Y := pairData (far hm hn k (compress R)) (far hm ht k (compress T))
  have hfar : mismatch F a b k = arcError Y := by
    have hm' : 0 ≤ mismatch F a b k := norm_nonneg _
    have hy' : 0 ≤ arcError Y := Real.sqrt_nonneg _
    have he' : mismatch F a b k^2 = arcError Y^2 :=
      mismatchE_sq (farE_ae c hf ha hm hn hd hk' hr.cut)
        (farE_ae c hf hb hm ht hd' hk' hq.cut)
    exact (le_of_sq_le_sq he'.le hy').antisymm (le_of_sq_le_sq he'.ge hm')
  unfold Y at hfar
  rw [far_represents hm hn,far_represents hm ht] at hfar
  have he' := (actual_distance hn ht ha' hz).trans (energy_contrast a b)
  rw [← hfar] at hL
  rw [← hfar,he'] at hU hS
  rw [observed,boundaryE_eq c hm hk hs ha hb hn ht hr.cut hq.cut,
      near_represents hm hn H k s.b (compress R) hp,
      near_represents hm ht H k s.b (compress T) hp,
      starValue,cross_from_columns hm hn ht (physical_column hm hn hk' hr.cut hs ha hp)
        (physical_column hm ht hk' hq.cut hs hb hp)]
  exact ⟨hL,hU,hS⟩

theorem columns_5_1 (c : ClassicalFacts H) (hJ : BesselNormalization H) (h₂ : TwoOrders H)
    (s : Survey) (hf : ForwardProblem S F) (g : Geometry S) (q : Observation) :
    let o := canonicalObservationE c h₂ q
    ∃ L d D : ℝ, 0 < L ∧ 0 < d ∧ 0 < D ∧
      (∀ k : ℝ, 1 ≤ k → ∀ a ∈ S, Columns.op (interior 1) (perimeter s)
        (bulk s o a k) (L*Real.sqrt (k⁻¹))) ∧
      ∀ N : ℝ, 0 < N → ∃ E : ℝ, 0 < E ∧ ∀ k : ℝ, 1 ≤ k → ∀ a ∈ S, ∀ b ∈ S,
        Integrable (sigSq (nearObservation o.green a s.b k-nearObservation o.green b s.b k))
          (endpoints (period s.b)) ∧
        d*mismatch F a b k ≤ Real.sqrt (observed s o a b k) ∧
        Real.sqrt (observed s o a b k) ≤ D*mismatch F a b k + E*k^(-N)*energyError a b ∧
        starValue s o a b k ≤ D*k^(-(3:ℝ)/2)*mismatch F a b k + E*k^(-N)*energyError a b := by
  let o := canonicalObservationE c h₂ q
  obtain ⟨M,C,hm,hc,h⟩ := all_cuts c g
  have hs (k : ℝ) (hk : 1 ≤ k) : pointSourcesE H s o S k :=
    canonicalSourcesE c h₂ s q (fun a ha => (h a ha).2.1) (zero_lt_one.trans_le hk)
  obtain ⟨L,hL,hW⟩ := disk_columns (S:=S) c hJ s hm hc
  obtain ⟨d,D,hd,hD,hU⟩ := full_modal_transfer c hJ s hf hm hc
  refine ⟨L,d,D,hL,hd,hD,?_,?_⟩
  · intro k hk a ha
    obtain ⟨hn,_,hA⟩ := h a ha
    obtain ⟨R,hr⟩ := hA k hk
    exact hW k hk o (hs k hk) a ha hn R hr
  intro N hN
  obtain ⟨E,hE,hu⟩ := hU N hN
  refine ⟨E,hE,?_⟩
  intro k hk a ha b hb
  obtain ⟨hn,hda,hA⟩ := h a ha
  obtain ⟨ht,hdb,hB⟩ := h b hb
  obtain ⟨R,hr⟩ := hA k hk
  obtain ⟨T,hq⟩ := hB k hk
  exact ⟨trace_integrable c hm hk (hs k hk) ha hb hn ht hr hq,
    hu k hk o (hs k hk) a ha b hb hn ht hda hdb R T hr hq⟩

#print axioms full_modal_transfer
#print axioms columns_5_1
end Helmholtz.Optimality.AngularParity.Disk.Wide
end
