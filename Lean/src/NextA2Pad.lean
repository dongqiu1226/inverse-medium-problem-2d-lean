import HourAInverse
import ScFilterBump

/-! Proposition 4.1. Fix the input annular plateau and the scalar
output shell before varying the coefficient or h. The two transition
regions of the annular input multiplier are disjoint. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc
open Set Filter MeasureTheory Metric
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (plateau plateau_exists plateau_compact)
open Helmholtz.Nontrapping.EscapeGraph (scaled_exists physicalFrame)
open scoped Real Topology ContDiff

theorem pad_exists {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) :
    ∃ φ : Plane → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (0:Plane) ∉ tsupport φ ∧ (∀ ξ, ‖φ ξ‖ ≤ 1) ∧
      ∀ ξ, ‖ξ‖ ∈ Icc r R → φ ξ = 1 := by
  obtain ⟨p,hp⟩ := plateau_exists (half_pos hr) (half_lt_self hr)
  obtain ⟨q,hq⟩ := plateau_exists (hr.trans_le hR) (lt_add_one R)
  let φ : Plane → ℂ := fun ξ => (((1-p ξ)*q ξ:ℝ):ℂ)
  have hφ : ContDiff ℝ ∞ φ :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_const.sub hp.1).mul hq.1)
  refine ⟨φ,hφ,?_,?_,?_,?_⟩
  · apply HasCompactSupport.intro (show IsCompact (tsupport q) from plateau_compact hq)
    intro ξ hξ
    simp [φ,image_eq_zero_of_notMem_tsupport hξ]
  · apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [ball_mem_nhds (0:Plane) (half_pos hr)] with ξ hξ
    have hx : ‖ξ‖ ≤ r/2 := by simpa using (mem_ball.mp hξ).le
    simp [φ,hp.2.2.2.1 ξ hx]
  · intro ξ
    have hi := hp.2.1 ξ
    have hj := hq.2.1 ξ
    rw [show ‖φ ξ‖ = ‖((1-p ξ)*q ξ:ℝ)‖ from Complex.norm_real _,
      Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hi.2) hj.1)]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hi.2) hj.2).trans (sub_le_self _ hi.1)
  intro ξ hξ
  simp [φ,hp.2.2.2.2 ξ hξ.1,hq.2.2.2.1 ξ hξ.2]

/-- Auxiliary envelope for §4.1 and §4.8.  Its positive set covers the
whole open annulus.  The actual user profile may have smaller support. -/
def radialBump : ContDiffBump (9/4:ℝ) := ⟨5/4,7/4,by norm_num,by norm_num⟩
def shell (r : ℝ) : ℂ := (radialBump r:ℂ)
def target (ξ : Plane) := shell ‖ξ‖

theorem shell_ok : AnnularShell shell := by
  refine ⟨Complex.continuous_ofReal.comp radialBump.continuous,?_,?_,?_,?_⟩
  · intro r
    rw [shell,Complex.norm_real,Real.norm_of_nonneg radialBump.nonneg]
    exact radialBump.le_one
  · rintro r ⟨hl,hu⟩
    have h : r ∈ closedBall (9/4:ℝ) radialBump.rIn := by
      rw [mem_closedBall,Real.dist_eq]
      change |r-9/4| ≤ 5/4
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    rw [shell,radialBump.one_of_mem_closedBall h,Complex.ofReal_one]
  · intro r hr
    have he : radialBump.rOut ≤ dist r (9/4:ℝ) := by
      rw [Real.dist_eq]
      change 7/4 ≤ |r-9/4|
      linarith [neg_le_abs (r-9/4)]
    rw [shell,radialBump.zero_of_le_dist he,Complex.ofReal_zero]
  intro r hr
  have he : radialBump.rOut ≤ dist r (9/4:ℝ) := by
    rw [Real.dist_eq]
    change 7/4 ≤ |r-9/4|
    linarith [le_abs_self (r-9/4)]
  rw [shell,radialBump.zero_of_le_dist he,Complex.ofReal_zero]

theorem target_covers {ℓ : Plane → ℂ}
    (hs : tsupport ℓ ⊆ {ξ : Plane | 1/2 < ‖ξ‖ ∧ ‖ξ‖ < 4}) :
    tsupport ℓ ⊆ tsupport target := by
  intro ξ hξ
  obtain ⟨hl,hu⟩ := hs hξ
  have hi : ‖ξ‖ ∈ ball (9/4:ℝ) radialBump.rOut := by
    rw [mem_ball,Real.dist_eq]
    change |‖ξ‖-9/4| < 7/4
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  exact subset_tsupport target (show target ξ ≠ 0 from
    Complex.ofReal_ne_zero.mpr (radialBump.pos_of_mem_ball hi).ne')

#print axioms target_covers

theorem target_smooth : ContDiff ℝ ∞ target := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases h : ξ = 0
  · subst ξ
    have he : target =ᶠ[𝓝 (0:Plane)] (fun _ => 0) := by
      filter_upwards [ball_mem_nhds (0:Plane) (by norm_num : (0:ℝ)<1/2)] with x hx
      exact shell_ok.2.2.2.1 _ (by simpa using (mem_ball.mp hx).le)
    exact contDiffAt_const.congr_of_eventuallyEq he
  exact (Complex.ofRealCLM.contDiff.comp radialBump.contDiff).contDiffAt.comp ξ
    (contDiffAt_norm ℝ h)

theorem target_compact : HasCompactSupport target := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:Plane) 4)
  intro ξ hξ
  exact shell_ok.2.2.2.2 _ (le_of_not_ge (by simpa [mem_closedBall] using hξ))

theorem target_multiplier :
    ∃ T : ℝ → LongChain.Op, LongChain.SymbolOf T target ∧ ∀ h, ‖T h‖ ≤ 1 :=
  scaled_exists physicalFrame target_smooth.continuous.measurable zero_le_one
    (fun ξ => shell_ok.2.1 ‖ξ‖)

theorem pad_operator {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) :
    ∃ (φ : Plane → ℂ) (P : ℝ → LongChain.Op), ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (0:Plane) ∉ tsupport φ ∧ (∀ ξ, ‖φ ξ‖ ≤ 1) ∧ (∀ ξ, ‖ξ‖ ∈ Icc r R → φ ξ = 1) ∧
      LongChain.SymbolOf P φ ∧ ∀ h, ‖P h‖ ≤ 1 := by
  obtain ⟨φ,hs,hk,hz,hn,he⟩ := pad_exists hr hR
  obtain ⟨P,hp,ho⟩ := scaled_exists physicalFrame hs.continuous.measurable zero_le_one hn
  exact ⟨φ,P,hs,hk,hz,hn,he,hp,ho⟩

theorem spatial_pad :
    ∃ θ : Plane → ℝ, plateau θ (4/3) (3/2) :=
  plateau_exists (by norm_num) (by norm_num)
#print axioms pad_exists
#print axioms shell_ok
#print axioms target_smooth
#print axioms target_compact
#print axioms target_multiplier
#print axioms pad_operator
#print axioms spatial_pad
end Helmholtz.Nontrapping.ShellGain.Arc
end
