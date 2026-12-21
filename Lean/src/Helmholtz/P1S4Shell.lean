import Helmholtz.P1S4Radial
import Helmholtz.P1S4Smooth
import Helmholtz.TwoTimes

/-! Lemma 4.4, C. A smooth annular multiplier has a smooth compactly
supported energy density. Fourier inversion in energy therefore
needs no distribution-valued delta assumption. -/
noncomputable section
open Set Filter Topology MeasureTheory FourierTransform
open Helmholtz.Data Helmholtz.P1S4Circle
open scoped Real ContDiff
namespace Helmholtz.P1S4Radial

structure Annular (f : Plane → ℂ) (l R : ℝ) : Prop where
  lower : 0 < l
  smooth : ContDiff ℝ ∞ f
  support : ∀ ξ, f ξ ≠ 0 → l ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R

variable {m l R : ℝ} {f : Plane → ℂ}

theorem Annular.compact (h : Annular f l R) : HasCompactSupport f := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Plane) R) ?_
  intro ξ hξ
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (h.support _ hξ).2

theorem Annular.shell_bounds (h : Annular f l R) (hm : 0 < m)
    (E : ℝ) (he : shell m f E ≠ 0) :
    E ∈ Icc (l^2/m) (R^2/m) := by
  have hξ : ∃ ξ, f ξ ≠ 0 ∧ ‖ξ‖ = Real.sqrt (m*E) := by
    by_contra! hξ
    have hg : ∀ θ, f (ray (Real.sqrt (m*E)) θ) = 0 := by
      intro θ
      by_contra hne
      exact hξ _ hne (by rw [ray_norm,abs_of_nonneg (Real.sqrt_nonneg _)])
    exact he (by simp [shell,hg])
  obtain ⟨ξ,hne,hv⟩ := hξ
  obtain ⟨h₁,h₂⟩ := h.support ξ hne
  rw [hv] at h₁ h₂
  have hp := Real.sqrt_pos.mp (h.lower.trans_le h₁)
  have ha := pow_le_pow_left₀ h.lower.le h₁ 2
  have hb := pow_le_pow_left₀ (Real.sqrt_nonneg _) h₂ 2
  rw [Real.sq_sqrt hp.le,mul_comm m E] at ha hb
  exact ⟨(div_le_iff₀ hm).mpr ha,(le_div_iff₀ hm).mpr hb⟩

theorem Annular.shell_compact (h : Annular f l R) (hm : 0 < m) :
    HasCompactSupport (shell m f) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun E => h.shell_bounds hm E)

theorem Annular.shell_smooth (h : Annular f l R) (hm : 0 < m) :
    ContDiff ℝ ∞ (shell m f) := by
  rw [contDiff_iff_contDiffAt]
  intro E
  by_cases he : 0 < E
  · let F : ℝ × ℝ → ℂ := fun p => f (ray (Real.sqrt (m*p.1)) p.2)
    have hs : ∀ y ∈ Ioi (0:ℝ), ∀ t ∈ Icc (-π) π, ContDiffAt ℝ ∞ F (y,t) := by
      intro y hy t _
      have hr : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Real.sqrt (m*q.1)) (y,t) :=
        (contDiffAt_const.mul contDiffAt_fst).sqrt (mul_pos hm hy).ne'
      have hr' := Complex.ofRealCLM.contDiff.contDiffAt.comp (y,t) hr
      have ht' := Complex.ofRealCLM.contDiff.contDiffAt.comp (y,t)
        (contDiffAt_snd (𝕜 := ℝ) (n := ∞))
      have hc : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ =>
          circleMap 0 (Real.sqrt (m*q.1)) q.2) (y,t) :=
        contDiffAt_const.add (hr'.mul ((ht'.mul contDiffAt_const).cexp))
      exact h.smooth.contDiffAt.comp (y,t)
        (coord.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp
          (y,t) hc)
    have hi := P1S4Smooth.smooth isOpen_Ioi isCompact_Icc hs (show E ∈ Ioi 0 from he)
    refine ((contDiffAt_const (c := (m:ℂ)/2)).mul hi).congr_of_eventuallyEq ?_
    filter_upwards with x
    unfold shell
    rw [integral_Icc_eq_integral_Ioc]
  · have hp := div_pos (sq_pos_of_pos h.lower) hm
    refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ((le_of_not_gt he).trans_lt hp)] with y hy
    by_contra hne
    exact (show y < l^2/m from hy).not_ge (h.shell_bounds hm y hne).1

def phase (t E : ℝ) : ℂ := Complex.exp (↑(-2 * π * E * t) * Complex.I)

def wave (m : ℝ) (f : Plane → ℂ) (t : ℝ) : ℂ :=
  ∫ ξ, phase t (‖ξ‖^2 / m) * f ξ

theorem Annular.wave_fourier (h : Annular f l R) (hm : 0 < m) (t : ℝ) :
    wave m f t = 𝓕 (shell m f) t := by
  let F := fun ξ : Plane => phase t (‖ξ‖^2/m)
  have hc : Continuous F := by unfold F phase; fun_prop
  rw [wave,shell_integral hm (fun ξ => phase t (‖ξ‖^2/m) * f ξ)
      (hc.mul h.smooth.continuous) (HasCompactSupport.mul_left (f := F) h.compact),
    Real.fourier_real_eq_integral_exp_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0:ℝ))
    (f := fun E => Complex.exp (↑(-2 * π * E * t) * Complex.I) • shell m f E) ?_]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro E hE
    have hv (θ : ℝ) : ‖ray (Real.sqrt (m*E)) θ‖^2/m = E := by
      rw [ray_norm,sq_abs,Real.sq_sqrt (mul_pos hm hE).le,mul_div_cancel_left₀ _ hm.ne']
    simp only [shell,hv,phase,smul_eq_mul,integral_const_mul]
    ring
  · intro E hE
    have hzero : shell m f E = 0 := by
      by_contra hne
      exact hE ((div_pos (sq_pos_of_pos h.lower) hm).trans_le (h.shell_bounds hm E hne).1)
    simp [hzero]

#print axioms Annular.compact
#print axioms Annular.shell_bounds
#print axioms Annular.shell_compact
#print axioms Annular.shell_smooth
#print axioms Annular.wave_fourier
end Helmholtz.P1S4Radial
end
