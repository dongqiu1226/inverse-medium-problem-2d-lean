import HourBCuts
import InxDerivativeKernel

/-! Physical versions of both upper inequalities of Lemma 5.1,
with the same two indices, the same free trace and the actual data.
No uniformity in frequency is required for continuity of each trace
difference on the angular parameter square. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Real
namespace Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Radial Helmholtz.Simple.CircularData Helmholtz.Concentration
open Helmholtz.HourD (ClassicalFacts BesselNormalization)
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

theorem trace_integrable (c : ClassicalFacts H) (hm : 0 ≤ M) (hk : 1 ≤ k)
    (hs : pointSourcesE H s o S k) (ha : a ∈ S) (hb : b ∈ S)
    (hn : MaterialBound M a.n) (ht : MaterialBound M b.n)
    (hr : CutAt H a k C R) (hq : CutAt H b k C T) :
    Integrable (sigSq (nearObservation o.green a s.b k-nearObservation o.green b s.b k))
      (endpoints (period s.b)) := by
  have hB := s.hd.trans s.hb
  have hB' := zero_lt_one.trans hB
  have hk' := zero_lt_one.trans_le hk
  have hi := inv_lt_one_of_one_lt₀ hB
  let p := source c.relations c.nicholson hi hk' hB' (full_geometry hB)
  have hp := source_value c.relations c.nicholson hi hk' hB' (full_geometry hB)
  have hpc : Continuous p :=
    (expanded_source c.relations c.nicholson (by positivity) hi hk' hB'
      (full_geometry hB) (c.graf k s.b hk' hB')).1
  have h₁ : Continuous (fun z : ℝ × ℝ ↦ p (z.1/s.b)) :=
    hpc.comp (continuous_fst.div_const _)
  have h₂ : Continuous (fun z : ℝ × ℝ ↦ p (z.2/s.b)) :=
    hpc.comp (continuous_snd.div_const _)
  have hv (A B : MapB) : Continuous (fun z : ℝ × ℝ ↦
      volumeProbe k A B (p (z.1/s.b)) (p (z.2/s.b))) :=
    continuous_const.mul ((continuous_bar.comp h₁).inner
      (A.continuous.comp (h₂.add (B.continuous.comp h₂))))
  let U := nearObservation o.green a s.b k
  let V := nearObservation o.green b s.b k
  have he : Continuous (Function.uncurry (U-V)) := by
    have h := boundaryE_point c hm hk hs ha hb hn ht hr.cut hq.cut
    dsimp only at h
    rw [near_represents hm hn H k s.b (compress R) hp,
      near_represents hm ht H k s.b (compress T) hp] at h
    simp only [pointProbe,add_sub_add_left_eq_sub] at h
    have he : Function.uncurry (U-V) = fun z : ℝ × ℝ ↦ (Real.sqrt k:ℂ) *
        (volumeProbe k (multiply hm hn) (correction k (compress R) (multiply hm hn))
          (p (z.1/s.b)) (p (z.2/s.b)) -
         volumeProbe k (multiply hm ht) (correction k (compress T) (multiply hm ht))
          (p (z.1/s.b)) (p (z.2/s.b))) :=
      funext fun z => h z.1 z.2
    rw [he]
    exact continuous_const.mul ((hv _ _).sub (hv _ _))
  exact (box_eq (G:=fun x y ↦ ‖(U-V) x y‖^2) (by unfold Helmholtz.Simple.PhaseLift.Joint; simpa only [Function.uncurry,Pi.pow_apply] using! he.norm.pow 2)
    (show 0 ≤ period s.b by unfold period; positivity)).1

theorem disk_columns (c : ClassicalFacts H) (hJ : BesselNormalization H)
    (s : Survey) (hm : 0 ≤ M) (hc : 0 ≤ C) :
    ∃ A : ℝ, 0 < A ∧ ∀ (k : ℝ), 1 ≤ k → ∀ (o : Observation),
      pointSourcesE H s o S k → ∀ a ∈ S, MaterialBound M a.n →
      ∀ R, CutAt H a k C R →
      Columns.op (interior 1) (perimeter s) (bulk s o a k) (A*Real.sqrt (k⁻¹)) := by
  have hB := s.hd.trans s.hb
  obtain ⟨A,hA,h⟩ := actual_synthesis c.relations c.nicholson hJ hB zero_lt_one hc hm
  refine ⟨A,hA,?_⟩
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
  have hw' : ‖W‖ ≤ A*Real.sqrt (k⁻¹) := by rw [Real.sqrt_inv,← div_eq_mul_inv]; exact hw
  exact op_from_columns (by positivity) (Wcol_cont k (correction k (compress R)
    (multiply hm hn)) hpc) hW hw' (physical_column hm hn hk' hr.cut hs ha hp)

def observed (s : Survey) (o : Observation) (a b : Medium) (k : ℝ) :=
  measureCost (period s.b) (nearObservation o.green a s.b k) (nearObservation o.green b s.b k)

def starValue (s : Survey) (o : Observation) (a b : Medium) (k : ℝ) :=
  Columns.cross (interior 1) (perimeter s) (Columns.wt (delta a b) (bulk s o a k))
    (bulk s o b k)

theorem modal_transfer (c : ClassicalFacts H) (hJ : BesselNormalization H)
    (s : Survey) (hf : ForwardProblem S F) (hm : 0 ≤ M) (hc : 0 ≤ C) :
    ∃ D E : ℝ, 0 < D ∧ 0 < E ∧ ∀ (k : ℝ), 1 ≤ k → ∀ (o : Observation),
      pointSourcesE H s o S k → ∀ a ∈ S, ∀ b ∈ S, MaterialBound M a.n → MaterialBound M b.n →
      ContDiff ℝ 1 a.n → ContDiff ℝ 1 b.n → ∀ R T, CutAt H a k C R → CutAt H b k C T →
      Real.sqrt (observed s o a b k) ≤ D*mismatch F a b k + E/k*energyError a b ∧
      starValue s o a b k ≤ (D+E)*(k⁻¹*Real.sqrt (k⁻¹)*mismatch F a b k +
        (k⁻¹)^3*energyError a b) := by
  have hB := s.hd.trans s.hb
  have hB' := zero_lt_one.trans hB
  have hi := inv_lt_one_of_one_lt₀ hB
  obtain ⟨_,D,_,hD,ht⟩ := transfer_and_star c.relations c.nicholson hJ hB zero_lt_one hc hm
  obtain ⟨E,hE,hu⟩ := ht 3 (by norm_num)
  refine ⟨D,E,hD,hE,?_⟩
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
  obtain ⟨_,hU,hS⟩ := hu k hk hg _ _ G _ _ _ _ (freeTrace H k s.b) hG hA hB₁ hx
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
  have h₃ : k^(-(3:ℝ)) = (k⁻¹)^3 := by
    rw [Real.rpow_neg hk'.le,inv_pow]
    norm_num
  have h₁ : k^(-(3:ℝ)/2) = k⁻¹*Real.sqrt (k⁻¹) := by
    rw [neg_div,Real.rpow_neg hk'.le,third_power hk',Real.sqrt_inv,mul_inv_rev,mul_comm]
  rw [← hfar,he',h₃] at hU hS
  rw [h₁] at hS
  have hm' : 0 ≤ mismatch F a b k := norm_nonneg _
  have hx' : 0 ≤ energyError a b := norm_nonneg _
  constructor
  · rw [observed,boundaryE_eq c hm hk hs ha hb hn ht hr.cut hq.cut,
      near_represents hm hn H k s.b (compress R) hp,
      near_represents hm ht H k s.b (compress T) hp]
    refine hU.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hx'))
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ hE.le
    have h₇ := inv_le_one_of_one_le₀ hk
    rw [pow_succ]
    exact mul_le_of_le_one_left (by positivity)
      (by simpa using pow_le_pow_left₀ (inv_nonneg.mpr hk'.le) h₇ 2)
  rw [starValue,cross_from_columns hm hn ht (physical_column hm hn hk' hr.cut hs ha hp)
    (physical_column hm ht hk' hq.cut hs hb hp)]
  refine hS.trans ?_
  rw [mul_add, mul_assoc D, mul_assoc E]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hE.le) (by positivity))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD.le) (by positivity))

#print axioms trace_integrable
#print axioms disk_columns
#print axioms modal_transfer
end Helmholtz.Optimality.AngularParity.Disk.Wide
end
