import FinishB2Slope
import Helmholtz.P1S4OscJet

/-! Use a second bump, strictly outside the backprojection support,
so that a slope is defined on the whole plane. Its derivatives on
the smaller closed disk do not depend on the extension. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder.Variation
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.Upper.Incoming Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.P1S5Prior
open Set Metric Filter
open scoped Topology ContDiff
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048

variable {S : Set Medium} {s : Survey} {n : Medium} {j : Fin 2} {x : Plane} {B : ℝ}

def shield (s : Survey) : ContDiffBump (0:Plane) :=
  ⟨(2*radiusMid s+s.D)/3,(radiusMid s+2*s.D)/3,
    by linarith [mid_gt s,s.hd],by linarith [mid_lt s]⟩

def rowSlope (s : Survey) (n : Medium) (j : Fin 2) (p : Face) :=
  shield s p.1 * slopeAt (view s.b n) p j

theorem rowSlope_eq (hx : ‖x‖ ≤ radiusMid s) (n : Medium) (j : Fin 2) (t : ℝ) :
    rowSlope s n j =ᶠ[𝓝 (x,t)] fun p => slopeAt (view s.b n) p j := by
  have hl : ‖x‖ < (shield s).rIn := by
    change ‖x‖ < (2*radiusMid s+s.D)/3
    linarith [mid_lt s]
  filter_upwards [(continuous_fst.norm.tendsto (x,t)).eventually (gt_mem_nhds hl)] with p hp
  rw [rowSlope,(shield s).one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hp.le),one_mul]

theorem rowSlope_regular (h : Uniform.Jets 3 0 (Boundary.interior s.D)
    (fun a : S => fun q => slopeAt (view s.b a.val) q j)) (hn : n ∈ S) :
    ContDiff ℝ 3 (rowSlope s n j) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : ‖p.1‖ < s.D
  · exact (((shield s).contDiff.comp contDiff_fst).contDiffAt).mul
      (h.regular ⟨n,hn⟩ p hp)
  have hl : (shield s).rOut < ‖p.1‖ := by
    change (radiusMid s+2*s.D)/3 < ‖p.1‖
    linarith [mid_lt s]
  apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
  filter_upwards [(continuous_fst.norm.tendsto p).eventually (lt_mem_nhds hl)] with z hz
  rw [rowSlope,(shield s).zero_of_le_dist (by simpa only [dist_zero_right] using hz.le),zero_mul]

theorem slice_budget (h : Uniform.Jets 3 0 (Boundary.interior s.D)
    (fun a : S => fun q => slopeAt (view s.b a.val) q j)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n ∈ S, ∀ t : ℝ,
      Budget s 3 (fun x => rowSlope s n j (x,t)) B := by
  obtain ⟨C,hC,hb⟩ := h.all_bounds
  let L := ContinuousLinearMap.inl ℝ Plane ℝ
  have hl : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    change ‖(v,(0:ℝ))‖ ≤ _
    simp [Prod.norm_def]
  refine ⟨6*C,by positivity,?_⟩
  intro n hn t
  have hr := rowSlope_regular h hn
  have ha : ContDiff ℝ 3 (fun x : Plane => (x,t)) := contDiff_id.prodMk contDiff_const
  have hL (x : Plane) : HasFDerivAt (fun y => (y,t)) L x :=
    (hasFDerivAt_id (𝕜:=ℝ) x).prodMk (hasFDerivAt_const t x)
  refine ⟨hr.comp ha,by positivity,?_⟩
  intro i hi x hx
  have hq := mem_closedBall_zero_iff.mp hx
  have hg (r : ℕ) (hr : r ≤ i) : ‖iteratedFDeriv ℝ r (rowSlope s n j) (x,t)‖ ≤ C := by
    rw [((rowSlope_eq hq n j t).iteratedFDeriv ℝ r).eq_of_nhds]
    exact hb ⟨n,hn⟩ (x,t) (hq.trans_lt (mid_lt s)) r (hr.trans hi)
  have hv := norm_iteratedFDeriv_comp_le hr ha (n:=i) (by exact_mod_cast hi) x
    hg (fun m hm _ => Helmholtz.P1S4Rows.affine_budget hL hl x m hm)
  have hf : (i.factorial:ℝ) ≤ 6 := by interval_cases i <;> norm_num [Nat.factorial]
  simp only [one_pow,mul_one] at hv
  exact hv.trans (mul_le_mul_of_nonneg_right hf hC)

def slopes (s : Survey) (n : Medium) (e : Bool) : Slopes :=
  fun j r x => rowSlope s n j (x,if e then (endpoint s.b (turn s.b n) r).2 else r.1)

theorem slope_budget {hs : SimpleFamily S} {R : ℝ} (h : RegularPolar hs R)
    (hne : S.Nonempty) (hr : s.b < R) (hj : AxisJets s S) (hc : ColumnJoint hs R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n ∈ S, ∀ e, SlopeControl s (slopes s n e) B := by
  have ha := slope_jets h hne hr hj hc
  choose B hB hB' using fun j => slice_budget (ha j)
  refine ⟨∑ j, B j,Finset.sum_nonneg fun j _ => hB j,?_⟩
  intro n hn e
  constructor
  · intro j
    have hd : SmoothDisk n R := by
      obtain ⟨a,rfl⟩ := covers hs hn
      exact smooth_disk hs hne a (h.simple a)
    have hm := (hd.chart (s.hd.trans s.hb) hr).measurable
    have hf := (rowSlope_regular (ha j) hn).continuous.measurable
    cases e
    · exact hf.comp (measurable_snd.prodMk measurable_fst.fst)
    exact hf.comp (measurable_snd.prodMk (hm.comp measurable_fst).snd)
  intro j r
  exact (hB' j n hn _).weaken
    (Finset.single_le_sum (f:=B) (fun i _ => hB i) (Finset.mem_univ j))

end Helmholtz.Simple.Upper.HalfOrder.Variation
end
