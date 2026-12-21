import InxRayBounds

/-! TeX 2184–2203. A concrete pair of smooth cutoffs. The double zero of
sech²−1 gives arbitrarily small C¹ norm at *every* thinner scale, without
a Sobolev embedding hypothesis. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Helmholtz.Instability.Strip

def lensHorizontal : ContDiffBump (0:ℝ) := ⟨1/4,1/3,by norm_num,by norm_num⟩
def lensVertical : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩

theorem horizontal_plateau (x : ℝ) (hx : x ∈ Ioo (-(1/4)) (1/4)) :
    lensHorizontal x = 1 := by
  apply lensHorizontal.one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
  exact abs_le.mpr ⟨hx.1.le,hx.2.le⟩

theorem vertical_plateau (y : ℝ) (hy : |y| ≤ 1) : lensVertical y = 1 := by
  apply lensVertical.one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
  exact hy

theorem bump_derivative (f : ContDiffBump (0:ℝ)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ y, |deriv f y| ≤ B := by
  have hc : ContDiff ℝ ∞ f := f.contDiff
  obtain ⟨B,hB⟩ := f.hasCompactSupport.deriv.exists_bound_of_continuous
    (hc.continuous_deriv (by simp))
  exact ⟨max 1 B,le_max_left _ _,fun y => by
    rw [← Real.norm_eq_abs]; exact (hB y).trans (le_max_right _ _)⟩

theorem smooth_profile (freq : ℝ) : ContDiff ℝ ∞ (profile freq) := by
  have hc : ContDiff ℝ ∞ (fun y : ℝ => Real.cosh (freq*y)) :=
    Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)
  exact (hc.inv (fun _ => (Real.cosh_pos _).ne')).pow 2

theorem smooth_term (freq v : ℝ) : ContDiff ℝ ∞ (cutoffTerm lensVertical freq v) :=
  (lensVertical.contDiff.comp (contDiff_id.div_const v)).mul
    ((smooth_profile freq).sub contDiff_const)

theorem term_nonpos (freq v y : ℝ) : cutoffTerm lensVertical freq v y ≤ 0 := by
  have hl := inv_le_one_of_one_le₀ (Real.one_le_cosh (freq*y))
  have hs : profile freq y ≤ 1 := pow_le_one₀ (inv_nonneg.mpr (Real.cosh_pos _).le) hl
  exact mul_nonpos_of_nonneg_of_nonpos lensVertical.nonneg (sub_nonpos.mpr hs)

theorem term_vanish (freq : ℝ) {v y : ℝ} (hv : 0 < v) (hy : 2*v ≤ |y|) :
    cutoffTerm lensVertical freq v y = 0 := by
  have hh : lensVertical (y/v) = 0 := by
    apply lensVertical.zero_of_le_dist
    rw [dist_zero_right,Real.norm_eq_abs,abs_div,abs_of_pos hv,le_div_iff₀ hv]
    exact hy
  rw [cutoffTerm,hh,zero_mul]

theorem profile_local (freq : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1/8 ∧ ∀ y : ℝ, |y| ≤ 2*w →
      |deriv (profile freq) y| ≤ η ∧ |profile freq y - 1| ≤ η * |y| := by
  have hs := smooth_profile freq
  have hz : deriv (profile freq) 0 = 0 := by rw [(profile_derivative freq 0).deriv];simp
  have hc := hs.continuous_deriv (by simp)
  obtain ⟨r,hr,h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) η hη
  let w := min (1/8) (r/4)
  have hw : 2*w < r := by unfold w;linarith [min_le_right ((1:ℝ)/8) (r/4)]
  have hd (z : ℝ) (hz' : |z| ≤ 2*w) : |deriv (profile freq) z| ≤ η := by
    have he := h (show dist z 0 < r by rw [dist_zero_right,Real.norm_eq_abs];exact hz'.trans_lt hw)
    rw [hz,dist_zero_right,Real.norm_eq_abs] at he
    exact he.le
  refine ⟨w,by unfold w;positivity,min_le_left _ _,fun y hy => ⟨hd _ hy,?_⟩⟩
  have step (a b : ℝ) (hab : a ≤ b) (ha : -(2*w) ≤ a) (hb : b ≤ 2*w) :
      |profile freq b - profile freq a| ≤ η*(b-a) :=
    slope_bound hab hs.continuous.continuousOn fun z hz' =>
      ⟨_,(hs.differentiable (by simp) z).hasDerivAt,
        hd z (abs_le.mpr ⟨ha.trans hz'.1.le,hz'.2.le.trans hb⟩)⟩
  have he : profile freq 0 = 1 := by simp [profile]
  obtain ⟨ha,hb⟩ := abs_le.mp hy
  rcases le_total 0 y with h₀ | h₀
  · simpa only [he,sub_zero,abs_of_nonneg h₀] using step 0 y h₀ (by linarith) hb
  · rw [abs_sub_comm,abs_of_nonpos h₀]
    simpa only [he,zero_sub] using step y 0 h₀ ha (by linarith)

theorem term_small (freq : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1/8 ∧ ∀ v : ℝ, 0 < v → v ≤ w → ∀ y : ℝ,
      |cutoffTerm lensVertical freq v y| ≤ ε ∧ |deriv (cutoffTerm lensVertical freq v) y| ≤ ε := by
  obtain ⟨B,hB,hb⟩ := bump_derivative lensVertical
  have hbp := zero_lt_one.trans_le hB
  let η := ε/(2*B+1)
  have hη : 0 < η := by unfold η;positivity
  have he : η*(2*B+1) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨w,hw,hw',h⟩ := profile_local freq hη
  refine ⟨w,hw,hw',fun v hv hv' y => ?_⟩
  by_cases hy : |y| ≤ 2*v
  · obtain ⟨hd,hg⟩ := h y (by linarith)
    have hu : |lensVertical (y/v)| ≤ 1 := by rw [abs_of_nonneg lensVertical.nonneg]; exact lensVertical.le_one
    have hh := hg.trans (mul_le_mul_of_nonneg_left hy hη.le)
    constructor
    · rw [cutoffTerm,abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) hu).trans (hh.trans ?_)
      nlinarith [mul_le_mul_of_nonneg_left hB hη.le]
    · have hf := ((lensVertical.contDiff : ContDiff ℝ ∞ lensVertical).differentiable (by simp) (y/v)).hasDerivAt
      have hd' := ((smooth_profile freq).differentiable (by simp) y).hasDerivAt
      have hm : HasDerivAt (cutoffTerm lensVertical freq v)
          (deriv lensVertical (y/v) * (1/v) * (profile freq y - 1) +
            lensVertical (y/v) * deriv (profile freq) y) y :=
        (hf.comp_of_eq y ((hasDerivAt_id' y).div_const v) rfl).mul (hd'.sub_const 1)
      rw [hm.deriv]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 1/v)]
      have h₁ := mul_le_mul (mul_le_mul_of_nonneg_right (hb (y/v))
        (by positivity : 0 ≤ 1/v)) hh (abs_nonneg _) (by positivity)
      have h₂ := (mul_le_of_le_one_left (abs_nonneg _) hu).trans hd
      have h₃ : B*(1/v)*(η*(2*v)) = 2*B*η := by field_simp
      linarith
  · have hloc : cutoffTerm lensVertical freq v =ᶠ[𝓝 y] (fun _ => 0) := by
      filter_upwards [continuous_abs.continuousAt.eventually (Ioi_mem_nhds (lt_of_not_ge hy))]
        with z hz
      exact term_vanish freq hv (le_of_lt hz)
    rw [hloc.eq_of_nhds,hloc.deriv_eq]
    simp [hε.le]

#print axioms horizontal_plateau
#print axioms vertical_plateau
#print axioms bump_derivative
#print axioms smooth_profile
#print axioms smooth_term
#print axioms term_nonpos
#print axioms term_vanish
#print axioms profile_local
#print axioms term_small
end Helmholtz.Instability.Strip
end
