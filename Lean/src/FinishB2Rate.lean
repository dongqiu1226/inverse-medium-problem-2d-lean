import FinishB2Diagonal

/-! Fix one member of the prior. Its density is bounded by compactness.
All other mixed densities can be estimated relative to the fixed one,
even when the pair of endpoints straddles the cut in arclength. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder.Variation
open Helmholtz.Data (Medium)
open Helmholtz.Interfaces
open Helmholtz.Simple.Upper.Incoming Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.Rigidity (circulation entryRate entry_difference)
open Helmholtz.Paper.WKB (horizontal vertical)
open Helmholtz.P1S5Prior
open Filter Set Metric
open scoped Topology ContDiff
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 4096

variable {s : Survey} {a b : Medium} {z : PhaseLift.Pair} {M R : ℝ}
  {S : Set Medium} {hs : SimpleFamily S}

theorem rate_gap (hr : s.b < R) (ha : SmoothDisk a R) (hb : SmoothDisk b R)
    (hg : PhaseLift.Regular (timeGap s a b) M)
    (he : boundaryPoint s.b z.1 ≠ boundaryPoint s.b z.2) :
    rate s.b a z.1 z.2 - rate s.b b z.1 z.2 =
      D₂ (timeGap s a b) z (0,1) (1,0) := by
  let p := timeGap s a b
  have hp := s.hd.trans s.hb
  have hf : (fun t => parameter s.b b z.1 t - parameter s.b a z.1 t) =ᶠ[𝓝 z.2]
      fun t => D₁ p (z.1,t) (1,0) := by
    have ht : Tendsto (fun t : ℝ => (z.1,t)) (𝓝 z.2) (𝓝 z) :=
      (continuous_const.prodMk continuous_id : Continuous (fun t : ℝ => (z.1,t))).tendsto z.2
    filter_upwards [ht.eventually (near_distinct he)] with t hx
    have hw : entryRate p z.1 t = D₁ p (z.1,t) (1,0) :=
      (horizontal (H:=p) (s:=z.1) (θ:=t) (hg.1 _)).deriv
    rw [← hw]
    have h := entry_difference (ha.away hp hr) (hb.away hp hr) hx
    change entryRate p z.1 t = _ at h
    rw [h,parameter,parameter]
    ring
  have hd : HasDerivAt (fun t => D₁ p (z.1,t)) (D₂ p z (0,1)) z.2 :=
    (hg.2.1 z).hasFDerivAt.comp_hasDerivAt z.2
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2))
  have hv := (evaluate_deriv hd (1,0)).congr_of_eventuallyEq hf
  have hl := ((hb.chart hp hr).vertical he).sub ((ha.chart hp hr).vertical he)
  rw [rate,rate,if_neg he,if_neg he,hv.unique hl]
  ring

theorem rate_compare (hr : s.b < R) (ha : SmoothDisk a R) (hb : SmoothDisk b R)
    (ga : PhaseLift.Regular (regularTime s a) M)
    (gb : PhaseLift.Regular (regularTime s b) M) (hz : z ∈ boxK s.b) :
    rate s.b a z.1 z.2 ≤ rate s.b b z.1 z.2 +
      |2*M| * circulation s.b*circulation s.b*circulation s.b := by
  have hq := timegap_second ga gb hz
  by_cases he : boundaryPoint s.b z.1 = boundaryPoint s.b z.2
  · rw [rate,rate,if_pos he,if_pos he,zero_add]
    have hc := Rigidity.circulation_pos (zero_lt_one.trans (s.hd.trans s.hb))
    positivity
  have hg : PhaseLift.Regular (timeGap s a b) (2*M) := by
    rw [relative]
    exact regular_sub ga gb
  let F := D₂ (timeGap s a b) z
  have h₀ : ‖F (0,1) (1,0)‖ ≤ ‖F‖ := by
    have h₁ := (F (0,1)).le_opNorm (1,0)
    have h₂ := F.le_opNorm (0,1)
    simp only [Prod.norm_def,norm_zero,norm_one,max_eq_left zero_le_one,
      max_eq_right zero_le_one,mul_one] at h₁ h₂
    exact h₁.trans h₂
  rw [add_comm,← sub_le_iff_le_add,rate_gap hr ha hb hg he]
  exact (le_abs_self _).trans (h₀.trans hq)

theorem rate_budget (h : RegularPolar hs R) (hne : S.Nonempty) (hr : s.b < R)
    (hg : ∀ a ∈ S, PhaseLift.Regular (regularTime s a) M) :
    ∃ A : ℝ, 0 < A ∧ ∀ a ∈ S, ∀ z ∈ boxK s.b, rate s.b a z.1 z.2 ≤ A^2 := by
  have hd (a : Medium) (ha : a ∈ S) : SmoothDisk a R := by
    obtain ⟨u,rfl⟩ := covers hs ha
    exact smooth_disk hs hne u (h.simple u)
  obtain ⟨b,hb⟩ := hne
  have hc := ((hd b hb).chart (s.hd.trans s.hb) hr).rate_cont
  obtain ⟨K,hK⟩ := (compact_box s.b).exists_bound_of_continuousOn hc.continuousOn
  let U := K + |2*M| * circulation s.b*circulation s.b*circulation s.b
  refine ⟨1+|U|,by positivity,?_⟩
  intro a ha z hz
  have ht : rate s.b b z.1 z.2 ≤ K := (le_abs_self _).trans (hK z hz)
  refine (rate_compare hr (hd a ha) (hd b hb) (hg a ha) (hg b hb) hz).trans ?_
  exact (add_le_add ht le_rfl).trans (show U ≤ (1+|U|)^2 by
    nlinarith [le_abs_self U,abs_nonneg U,sq_nonneg |U|])

#print axioms rate_budget
end Helmholtz.Simple.Upper.HalfOrder.Variation
end
