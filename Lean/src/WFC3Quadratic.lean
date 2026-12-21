import WFC3Cutoff
import Helmholtz.Data

/-! TeX 2190–2199. Exact extraction of the double zero. No division
by the small width in the smooth extension to v = 0. -/
noncomputable section
open Filter Set Helmholtz.Data
open scoped Topology ContDiff
namespace Helmholtz.Instability.Strip

theorem smooth_dslope_zero {f : ℝ → ℝ} (hc : ContDiff ℝ ∞ f) (ha : AnalyticAt ℝ f 0) :
    ContDiff ℝ ∞ (dslope f 0) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    obtain ⟨p,hp⟩ := ha
    exact (show AnalyticAt ℝ (dslope f 0) 0 from ⟨_,hp.has_fpower_series_dslope_fslope⟩).contDiffAt
  · have h : ContDiffAt ℝ ∞ (fun t => (t-0)⁻¹ • (f t-f 0)) x :=
      ((contDiffAt_id.sub contDiffAt_const).inv (sub_ne_zero.mpr hx)).smul
        (hc.contDiffAt.sub contDiffAt_const)
    exact h.congr_of_eventuallyEq (dslope_eventuallyEq_slope_of_ne f hx)

def quadratic (freq : ℝ) := dslope (dslope (profile freq) 0) 0

theorem quadratic_smooth (freq : ℝ) : ContDiff ℝ ∞ (quadratic freq) := by
  have hc : ContDiff ℝ ω (fun y : ℝ => Real.cosh (freq*y)) :=
    Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)
  have hh : ContDiff ℝ ω (profile freq) :=
    (hc.inv (fun _ => (Real.cosh_pos _).ne')).pow 2
  have ha : AnalyticAt ℝ (profile freq) 0 := hh.contDiffAt.analyticAt
  refine smooth_dslope_zero (smooth_dslope_zero (smooth_profile freq) ha) ?_
  obtain ⟨p,hp⟩ := ha
  exact ⟨_,hp.has_fpower_series_dslope_fslope⟩

theorem quadratic_identity (freq t : ℝ) :
    profile freq t - 1 = t^2 * quadratic freq t := by
  have h := sub_smul_dslope (profile freq) 0 t
  have h' := sub_smul_dslope (dslope (profile freq) 0) 0 t
  have h₀ : profile freq 0 = 1 := by simp [profile]
  have hd : dslope (profile freq) 0 0 = 0 := by
    rw [dslope_same,(profile_derivative freq 0).deriv]
    simp
  rw [sub_zero,smul_eq_mul,h₀] at h
  rw [sub_zero,smul_eq_mul,hd,sub_zero] at h'
  rw [← h,← h',quadratic,pow_two,mul_assoc]

def unitSheet (freq v : ℝ) (z : Plane) : ℂ :=
  ↑(lensHorizontal (z 0) * lensVertical (z 1) * (z 1)^2 * quadratic freq (v*z 1))

def sheet (freq v : ℝ) (z : Plane) : ℂ :=
  ↑(lensHorizontal (z 0) * cutoffTerm lensVertical freq v (z 1))

theorem sheet_rescale (freq : ℝ) {v : ℝ} (hv : v ≠ 0) (z : Plane) :
    sheet freq v !₂[z 0,v*z 1] = (v:ℂ)^2 * unitSheet freq v z := by
  change ((lensHorizontal (z 0) * cutoffTerm lensVertical freq v (v*z 1) : ℝ):ℂ) = _
  rw [cutoffTerm,mul_div_cancel_left₀ _ hv,quadratic_identity]
  unfold unitSheet
  push_cast
  ring

theorem sheet_joint (freq : ℝ) : ContDiff ℝ ∞ (Function.uncurry (unitSheet freq)) := by
  have hx : ContDiff ℝ ∞ (fun p : ℝ × Plane => p.2 0) :=
    (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hy : ContDiff ℝ ∞ (fun p : ℝ × Plane => p.2 1) :=
    (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).contDiff.comp contDiff_snd
  exact Complex.ofRealCLM.contDiff.comp
    ((((lensHorizontal.contDiff.comp hx).mul (lensVertical.contDiff.comp hy)).mul
      (hy.pow 2)).mul ((quadratic_smooth freq).comp (contDiff_fst.mul hy)))

theorem sheet_smooth (freq v : ℝ) : ContDiff ℝ ∞ (unitSheet freq v) :=
  (sheet_joint freq).comp (contDiff_const.prodMk contDiff_id)

theorem sheet_support (freq v : ℝ) :
    tsupport (unitSheet freq v) ⊆ Metric.closedBall (0:Plane) 3 := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro z hz
  have hx : |z 0| < 1/3 := by
    by_contra! h
    have hb : lensHorizontal (z 0) = 0 := by
      apply lensHorizontal.zero_of_le_dist
      rw [dist_zero_right,Real.norm_eq_abs]
      exact h
    exact hz (by simp [unitSheet,hb])
  have hy : |z 1| < 2 := by
    by_contra! h
    have hb : lensVertical (z 1) = 0 := by
      apply lensVertical.zero_of_le_dist
      rw [dist_zero_right,Real.norm_eq_abs]
      exact h
    exact hz (by simp [unitSheet,hb])
  rw [Metric.mem_closedBall,dist_zero_right]
  have hs : ‖z‖^2 ≤ (1/3:ℝ)^2 + 2^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) hx.le 2)
      (pow_le_pow_left₀ (abs_nonneg _) hy.le 2)
  nlinarith

#print axioms smooth_dslope_zero
#print axioms quadratic_smooth
#print axioms quadratic_identity
#print axioms sheet_rescale
#print axioms sheet_joint
#print axioms sheet_smooth
#print axioms sheet_support
end Helmholtz.Instability.Strip
end
