import NextB1Taylor

/-! A single radial division suffices for the distance once the
normalized geodesic equation has supplied its first slope. Only local
C³ regularity of this slope is used, even on the zero-radius face. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary.Jets
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.P1S5Polar (Polar Coeffs)
open Helmholtz.WFB1.Paths (base quotient quotient_exact quotient_zero quotient_smooth)
open scoped Topology Real ContDiff unitInterval
set_option maxHeartbeats 2400000

variable {n : Medium} {p : Polar} {f g : Polar → ℝ}

def divided (f : Polar → ℝ) (p : Polar) :=
  if p.2.1 = 0 then fderiv ℝ f p e else (f p - f (face p)) / p.2.1

theorem face_eq (hp : p.2.1 = 0) : face p = p := by
  unfold face
  rw [← hp]

theorem face_smooth : ContDiff ℝ ∞ face :=
  contDiff_fst.prodMk (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd))

theorem divided_eq (f : Polar → ℝ) (p : Polar) :
    f p = f (face p) + p.2.1 * divided f p := by
  rw [divided]
  split_ifs with h
  · rw [face_eq h,h,zero_mul,add_zero]
  rw [mul_div_cancel₀ _ h]
  ring

theorem divided_global (hf : ContDiff ℝ 3 f) : divided f = quotient r e f := by
  funext p
  by_cases hz : p.2.1 = 0
  · rw [divided,if_pos hz,quotient_zero r e _ (show r p = 0 from hz)]
  have he := quotient_exact r e (hf.of_le (by norm_num)) p
  rw [base_eq] at he
  change f p = f (face p) + p.2.1 * quotient r e f p at he
  rw [divided,if_neg hz,he,add_sub_cancel_left,mul_comm,mul_div_cancel_right₀ _ hz]

theorem local_extension (hf : ContDiffAt ℝ 3 f p) :
    ∃ g : Polar → ℝ, ContDiff ℝ 3 g ∧ f =ᶠ[𝓝 p] g := by
  obtain ⟨δ,hδ,hu⟩ := Metric.mem_nhds_iff.mp (hf.eventually (by norm_num))
  let χ : ContDiffBump p := ⟨δ/3,δ/2,by linarith,by linarith⟩
  refine ⟨fun q => χ q * f q,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro q
    by_cases hq : q ∈ ball p δ
    · exact χ.contDiff.contDiffAt.mul (hu hq)
    have hd : χ.rOut < dist q p :=
      (half_lt_self hδ).trans_le (le_of_not_gt hq)
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [((continuous_id.dist continuous_const).tendsto q).eventually
      (lt_mem_nhds hd)] with w hw
    erw [χ.zero_of_le_dist hw.le,zero_mul]
  filter_upwards [χ.eventuallyEq_one] with q hq
  change χ q = 1 at hq
  rw [hq,one_mul]

theorem divided_regular (hf : ContDiffAt ℝ 3 f p) (hg : ContDiffAt ℝ 3 f (face p)) :
    ContDiffAt ℝ 2 (divided f) p := by
  by_cases hz : p.2.1 = 0
  · obtain ⟨g,hg,he⟩ := local_extension hf
    have hd : ContDiff ℝ 2 (divided g) := by
      rw [divided_global hg]
      exact quotient_smooth r e (n:=2) hg
    have ht := face_smooth.continuous.tendsto p
    rw [face_eq hz] at ht
    apply hd.contDiffAt.congr_of_eventuallyEq
    filter_upwards [he,ht.eventually he,eventually_eventually_nhds.mpr he] with q hq hq' hu
    change f =ᶠ[𝓝 q] g at hu
    rw [divided,divided,hq,hq',hu.fderiv_eq]
  have hc : ContDiffAt ℝ 3 (fun q => f q - f (face q)) p :=
    hf.sub (hg.comp p (face_smooth.of_le (by decide : (3 : WithTop ℕ∞) ≤ ∞)).contDiffAt)
  have hh : ContDiffAt ℝ 3 (fun q : Polar => q.2.1) p :=
    (contDiff_fst.comp contDiff_snd).contDiffAt
  apply ((hc.div hh hz).of_le (by norm_num : (2:WithTop ℕ∞) ≤ 3)).congr_of_eventuallyEq
  filter_upwards [hh.continuousAt.eventually_ne hz] with q hq
  exact if_neg hq

#print axioms divided_regular
end Helmholtz.Simple.Upper.Incoming.Boundary.Jets
end
