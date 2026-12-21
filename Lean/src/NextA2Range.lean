import NextA2Sample
import Helmholtz.P1S4Joint
import Helmholtz.P1S4Window

/-! Restrict the auxiliary (independent) arguments m(x), n(x) to a
slightly larger compact subset of the positive quadrant. No spatial
derivative of order > 1 is required in this construction. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc
open Set Filter Metric Helmholtz.P1S4Joint Helmholtz.P1S4Regular Helmholtz.ShortSymbol
open scoped Topology ContDiff

structure RangeCut (ρ : ℝ → ℝ) (l u : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ρ
  compact : HasCompactSupport ρ
  pos : ∀ y ∈ tsupport ρ, 0 < y
  one : ∀ y ∈ Icc l u, ρ y = 1
  nn : ∀ y, 0 ≤ ρ y
  le_one : ∀ y, ρ y ≤ 1

variable {ρ : ℝ → ℝ} {l u L c : ℝ} {m n : Plane → ℝ}

theorem range_cut (hl : 0 < l) (hu : l ≤ u) : ∃ ρ, RangeCut ρ l u := by
  let b : ContDiffBump ((u+l)/2) := ⟨(u-l)/2+l/4,u/2,by linarith,by linarith⟩
  refine ⟨b,b.contDiff,b.hasCompactSupport,?_,?_,(fun _ => b.nonneg),(fun _ => b.le_one)⟩
  · intro y hy
    rw [b.tsupport_eq,mem_closedBall,Real.dist_eq] at hy
    change |y - (u+l)/2| ≤ u/2 at hy
    linarith [(abs_le.mp hy).1]
  rintro y ⟨hy,hz⟩
  apply b.one_of_mem_closedBall
  rw [mem_closedBall,Real.dist_eq]
  change |y-(u+l)/2| ≤ (u-l)/2+l/4
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- A smooth bounded reciprocal on the real line agreeing with
the true reciprocal on [c,∞). -/
theorem safe_reciprocal (hc : 0 < c) :
    ∃ r : ℝ → ℝ, ContDiff ℝ ∞ r ∧ ∀ y, c ≤ y → r y = y⁻¹ := by
  let b : ContDiffBump (0:ℝ) := ⟨c/2,c,half_pos hc,half_lt_self hc⟩
  refine ⟨fun y => (1-b y)/y,?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y = 0
    · subst y
      apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [ball_mem_nhds (0:ℝ) (half_pos hc)] with z hz
      have hb : z ∈ closedBall (0:ℝ) b.rIn := ball_subset_closedBall hz
      simp [b.one_of_mem_closedBall hb]
    exact (contDiffAt_const.sub b.contDiff.contDiffAt).div contDiffAt_id hy
  intro y hy
  have hb : b.rOut ≤ dist y 0 := by
    rw [Real.dist_eq,sub_zero,abs_of_pos (hc.trans_le hy)]
    exact hy
  simp [b.zero_of_le_dist hb,one_div]

def pairCut (ρ : ℝ → ℝ) (p : ℝ × ℝ) := ρ p.1 * ρ p.2
def weightExt (ρ : ℝ → ℝ) (p : ℝ × ℝ) := pairCut ρ p / Real.sqrt (p.1*p.2)
def samplePair (m n : Plane → ℝ) (x : Plane) := (m x,n x)
def sampleAt (m n : Plane → ℝ) (x : Plane) : Parameters := (samplePair m n x,x)

structure Values (m n : Plane → ℝ) (l u : ℝ) : Prop where
  left : ∀ x, m x ∈ Icc l u
  right : ∀ x, n x ∈ Icc l u

structure Media (m n : Plane → ℝ) (l u L : ℝ) : Prop extends Values m n l u where
  leftCont : Continuous m
  rightCont : Continuous n
  leftLip : ∀ x y, |m y-m x| ≤ L*‖x-y‖
  rightLip : ∀ x y, |n y-n x| ≤ L*‖x-y‖

theorem Media.pair (h : Media m n l u L) : Sample (samplePair m n) L := by
  refine ⟨h.leftCont.prodMk h.rightCont,?_⟩
  intro x y
  change ‖(m y-m x,n y-n x)‖ ≤ _
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (h.leftLip x y) (h.rightLip x y)

theorem Media.sample (h : Media m n l u L) (hl : 1 ≤ L) : Sample (sampleAt m n) L := by
  refine ⟨h.pair.cont.prodMk continuous_id,?_⟩
  intro x y
  change ‖(samplePair m n y-samplePair m n x,y-x)‖ ≤ _
  rw [Prod.norm_def,norm_sub_rev y x]
  exact max_le (h.pair.diff x y) (le_mul_of_one_le_left (norm_nonneg _) hl)

namespace RangeCut
variable (h : RangeCut ρ l u)
include h

theorem pair_smooth : ContDiff ℝ ∞ (pairCut ρ) :=
  (h.smooth.comp contDiff_fst).mul (h.smooth.comp contDiff_snd)

theorem pair_compact : HasCompactSupport (pairCut ρ) := by
  apply HasCompactSupport.intro (h.compact.isCompact.prod h.compact.isCompact)
  intro p hp
  by_contra hn
  change ρ p.1 * ρ p.2 ≠ 0 at hn
  exact hp ⟨subset_tsupport _ (left_ne_zero_of_mul hn),
    subset_tsupport _ (right_ne_zero_of_mul hn)⟩

theorem pair_pos {p : ℝ × ℝ} (hp : p ∈ tsupport (pairCut ρ)) : 0 < p.1 ∧ 0 < p.2 := by
  have ht : tsupport (pairCut ρ) ⊆ tsupport ρ ×ˢ tsupport ρ := by
    apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
    intro q hq
    change ρ q.1 * ρ q.2 ≠ 0 at hq
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hq),
      subset_tsupport _ (right_ne_zero_of_mul hq)⟩
  exact ⟨h.pos _ (ht hp).1,h.pos _ (ht hp).2⟩

theorem pair_one (hv : Values m n l u) (x : Plane) :
    pairCut ρ (samplePair m n x) = 1 := by
  simp [pairCut,samplePair,h.one _ (hv.left x),h.one _ (hv.right x)]

theorem weight_smooth : ContDiff ℝ ∞ (weightExt ρ) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p ∈ tsupport (pairCut ρ)
  · obtain ⟨hp,hq⟩ := h.pair_pos hp
    have hpos := mul_pos hp hq
    exact h.pair_smooth.contDiffAt.div
      ((contDiffAt_fst.mul contDiffAt_snd).sqrt hpos.ne')
      (Real.sqrt_pos.mpr hpos).ne'
  apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp] with q hq
  change pairCut ρ q = 0 at hq
  simp [weightExt,hq]

theorem weight_compact : HasCompactSupport (weightExt ρ) := by
  apply HasCompactSupport.intro h.pair_compact.isCompact
  intro p hp
  simp [weightExt,image_eq_zero_of_notMem_tsupport hp]

theorem weight_sample (hv : Values m n l u) :
    weightExt ρ ∘ samplePair m n = inputWeight m n := by
  funext x
  rw [Function.comp_apply,weightExt,h.pair_one hv,one_div] <;> rfl

end RangeCut
end Helmholtz.Nontrapping.ShellGain.Arc
end
