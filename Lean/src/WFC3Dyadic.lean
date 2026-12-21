import WFC3Cutoff
import Helmholtz.Data

/-! TeX 2184–2203. Smooth, compactly supported dyadic contrasts on the
physical Euclidean plane, with uniform C¹ smallness for all positive P. -/
noncomputable section
open Set Helmholtz.Data
open scoped ContDiff
namespace Helmholtz.Instability.Strip

def average (freq w : ℝ) (P : ℕ) (y : ℝ) :=
  (∑ j ∈ Finset.range P, cutoffTerm lensVertical freq (width w (j+1)) y) / (P:ℝ)

def lens (freq w : ℝ) (P : ℕ) (z : Plane) := lensHorizontal (z 0) * average freq w P (z 1)

theorem lens_eq (freq w : ℝ) (P : ℕ) (z : Plane) :
    1 + lens freq w P z = background lensHorizontal lensVertical freq w P (z 0) (z 1) := by
  unfold lens average background
  ring

theorem smooth_average (freq w : ℝ) (P : ℕ) : ContDiff ℝ ∞ (average freq w P) :=
  (ContDiff.sum (s := Finset.range P)
    (fun j _ => smooth_term freq (width w (j+1)))).div_const _

theorem smooth_lens (freq w : ℝ) (P : ℕ) : ContDiff ℝ ∞ (lens freq w P) :=
  (lensHorizontal.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff).mul
    ((smooth_average freq w P).comp (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).contDiff)

theorem lens_nonpos (freq w : ℝ) (P : ℕ) (z : Plane) : lens freq w P z ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos lensHorizontal.nonneg
    (div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos fun _ _ => term_nonpos _ _ _)
      (Nat.cast_nonneg _))

theorem width_bounds {w : ℝ} (hw : 0 < w) (j : ℕ) : 0 < width w j ∧ width w j ≤ w := by
  unfold width
  exact ⟨by positivity,div_le_self hw.le (one_le_pow₀ (by norm_num))⟩

theorem lens_support (freq : ℝ) {w : ℝ} (hw : 0 < w) (hu : w ≤ 1/8) (P : ℕ) :
    tsupport (lens freq w P) ⊆ Metric.ball 0 (1/2 : ℝ) := by
  refine Subset.trans (closure_minimal ?_ (show IsClosed (Metric.closedBall (0:Plane) (5/12))
    from Metric.isClosed_closedBall)) (Metric.closedBall_subset_ball (by norm_num))
  intro z hz
  change lensHorizontal (z 0) * average freq w P (z 1) ≠ 0 at hz
  have hx : |z 0| < 1/3 := by
    by_contra! h
    have he : lensHorizontal (z 0) = 0 := by
      apply lensHorizontal.zero_of_le_dist
      rw [dist_zero_right,Real.norm_eq_abs]
      exact h
    exact hz (by rw [he,zero_mul])
  have hy : |z 1| < 1/4 := by
    by_contra! h
    have he (j : ℕ) (_ : j ∈ Finset.range P) :
        cutoffTerm lensVertical freq (width w (j+1)) (z 1) = 0 :=
      term_vanish freq (width_bounds hw _).1 (by linarith [(width_bounds hw (j+1)).2])
    apply hz
    rw [average,Finset.sum_eq_zero he,zero_div,mul_zero]
  rw [Metric.mem_closedBall,dist_zero_right]
  have hs : ‖z‖^2 ≤ (5/12:ℝ)^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,Real.norm_eq_abs]
    linarith [pow_le_pow_left₀ (abs_nonneg _) hx.le 2,pow_le_pow_left₀ (abs_nonneg _) hy.le 2]
  nlinarith

theorem average_bound {P : ℕ} (hp : 0 < P) {ε : ℝ} (u : ℕ → ℝ)
    (h : ∀ j, |u j| ≤ ε) :
    |(∑ j ∈ Finset.range P, u j) / (P:ℝ)| ≤ ε := by
  have hp' : 0 < (P:ℝ) := by positivity
  rw [abs_div,abs_of_pos hp',div_le_iff₀ hp']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm] using
    (Finset.sum_le_sum (s := Finset.range P) (fun j _ => h j))

theorem average_small (freq : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1/8 ∧ ∀ P : ℕ, 0 < P → ∀ y : ℝ,
      |average freq w P y| ≤ ε ∧ |deriv (average freq w P) y| ≤ ε := by
  obtain ⟨w,hw,hu,h⟩ := term_small freq hε
  refine ⟨w,hw,hu,fun P hp y => ?_⟩
  let f (j : ℕ) := cutoffTerm lensVertical freq (width w (j+1))
  have hh (j : ℕ) : |f j y| ≤ ε ∧ |deriv (f j) y| ≤ ε :=
    h _ (width_bounds hw _).1 (width_bounds hw _).2 y
  have hd : HasDerivAt (average freq w P)
      ((∑ j ∈ Finset.range P, deriv (f j) y) / (P:ℝ)) y :=
    (HasDerivAt.fun_sum (A:=f) (u:=Finset.range P) (fun j _ =>
      ((smooth_term freq (width w (j+1))).differentiable (by simp) y).hasDerivAt)).div_const _
  rw [hd.deriv]
  exact ⟨average_bound hp _ (fun j => (hh j).1),average_bound hp _ (fun j => (hh j).2)⟩

theorem projection_le (i : Fin 2) : ‖(EuclideanSpace.proj i : Plane →L[ℝ] ℝ)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [one_mul]
  exact PiLp.norm_apply_le z i

theorem lens_small (freq : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1/8 ∧ ∀ P : ℕ, 0 < P → ∀ z : Plane,
      |lens freq w P z| ≤ ε ∧ ‖fderiv ℝ (lens freq w P) z‖ ≤ ε := by
  obtain ⟨B,hB,hb⟩ := bump_derivative lensHorizontal
  have hb' := zero_lt_one.trans_le hB
  let η := ε/(1+B)
  have hη : 0 < η := by unfold η;positivity
  have he : η*(1+B) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨w,hw,hu,h⟩ := average_small freq hη
  refine ⟨w,hw,hu,fun P hp z => ?_⟩
  obtain ⟨ha,hd⟩ := h P hp (z 1)
  have hh : |lensHorizontal (z 0)| ≤ 1 := by rw [abs_of_nonneg lensHorizontal.nonneg];exact lensHorizontal.le_one
  constructor
  · rw [lens,abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hh).trans (ha.trans ?_)
    nlinarith
  let X : Plane →L[ℝ] ℝ := EuclideanSpace.proj 0
  let Y : Plane →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hx := ((lensHorizontal.contDiff : ContDiff ℝ ∞ lensHorizontal).differentiable (by simp) (X z)).hasDerivAt.comp_hasFDerivAt
    z X.hasFDerivAt
  have hy := ((smooth_average freq w P).differentiable (by simp) (Y z)).hasDerivAt.comp_hasFDerivAt
    z Y.hasFDerivAt
  have heq : fderiv ℝ (lens freq w P) z =
      lensHorizontal (z 0) • (deriv (average freq w P) (z 1) • Y) +
      average freq w P (z 1) • (deriv lensHorizontal (z 0) • X) := (hx.mul hy).fderiv
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,norm_smul,norm_smul]
  simp only [Real.norm_eq_abs]
  have h₁ : |deriv (average freq w P) (z 1)| * ‖Y‖ ≤ η :=
    (mul_le_of_le_one_right (abs_nonneg _) (projection_le 1)).trans hd
  have h₂ : |deriv lensHorizontal (z 0)| * ‖X‖ ≤ B :=
    (mul_le_of_le_one_right (abs_nonneg _) (projection_le 0)).trans (hb _)
  have h₃ := (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hh).trans h₁
  have h₄ := mul_le_mul ha h₂ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hη.le
  linarith

#print axioms lens_eq
#print axioms smooth_average
#print axioms smooth_lens
#print axioms lens_nonpos
#print axioms width_bounds
#print axioms lens_support
#print axioms average_bound
#print axioms average_small
#print axioms projection_le
#print axioms lens_small
end Helmholtz.Instability.Strip
end
