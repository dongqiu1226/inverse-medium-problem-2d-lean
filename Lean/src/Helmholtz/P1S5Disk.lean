import Helmholtz.P1S5Move
import Helmholtz.P1S5Derivative

/-!
Class C. Lemma 5.5, source/main.tex 1667–1678.
Continuity of the homogeneous Fourier coordinate in the ordinary L²
norm on each fixed disk. Only this continuity is needed to enlarge
the class of tests on the slightly larger disk.
-/
noncomputable section
namespace Helmholtz.P1S5Gain
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Kernel Helmholtz.P1S5Riesz MeasureTheory Metric Set Filter FourierTransform
set_option maxHeartbeats 1000000

def areaCost (r : ℝ) := 1 + volume.real (closedBall (0:Plane) r)

variable {r : ℝ} {v : Contrast} {u : State}

theorem Inside.l1 (hv : Inside r v) : (∫ x, ‖v x‖) ≤ areaCost r * ‖v‖ := by
  by_cases he : v = 0
  · subst v
    rw [norm_zero,mul_zero]
    refine le_of_eq (integral_eq_zero_of_ae ?_)
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure Plane)] with x hx
    rw [hx,Pi.zero_apply,norm_zero]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr he)
  let K := closedBall (0:Plane) r
  have hk : Integrable (K.indicator (fun _ => ‖v‖^2)) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  rw [← integral_const_mul]
  refine (integral_mono_ae (hv.integrable.norm.const_mul ‖v‖) (hk.add (real_int v)) ?_).trans ?_
  · filter_upwards [hv] with x hx
    rw [Pi.add_apply]
    by_cases hm : x ∈ K
    · rw [indicator_of_mem hm,Real.norm_eq_abs]
      nlinarith [sq_abs (v x),sq_nonneg (‖v‖ - |v x|)]
    have h : r ≤ ‖x‖ := (not_le.mp (by simpa [K,mem_closedBall] using hm : ¬ ‖x‖ ≤ r)).le
    simp [indicator_of_notMem hm,hx h]
  simp only [Pi.add_apply]
  rw [integral_add hk (real_int v),integral_indicator measurableSet_closedBall,
    setIntegral_const,smul_eq_mul,← real_energy,areaCost]
  exact le_of_eq (by ring)

theorem Inside.uniform (hv : Inside r v) :
    ∀ᵐ ξ ∂volume, ‖freq v ξ‖ ≤ areaCost r * ‖v‖ := by
  filter_upwards [lift_fourier hv.integrable] with ξ hξ
  rw [hξ]
  refine (VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
    (innerₗ Plane) (liftR v) ξ).trans ?_
  simpa [liftR] using hv.l1

theorem Inside.major (hv : Inside r v) :
    ∀ᵐ ξ ∂volume, ‖riesz v ξ‖ ≤
      (areaCost r * ‖v‖)^2 * localKernel ξ + ‖freq v ξ‖^2 := by
  filter_upwards [hv.uniform] with ξ hξ
  rw [riesz,Real.norm_of_nonneg (by positivity)]
  rcases le_or_gt ‖ξ‖ 2 with h|h
  · refine le_add_of_le_of_nonneg ?_ (sq_nonneg _)
    have hm : ξ ∈ closedBall (0:Plane) 2 := by simpa [mem_closedBall] using h
    rw [localKernel,indicator_of_mem hm,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hξ _) (by positivity)
  exact le_add_of_nonneg_of_le (mul_nonneg (sq_nonneg _) (local_nonneg _))
    (div_le_self (sq_nonneg _) (by linarith))

theorem Inside.riesz_int (hv : Inside r v) : Integrable (riesz v) := by
  have hm := (Lp.stronglyMeasurable (freq v)).measurable
  exact ((local_int.const_mul ((areaCost r * ‖v‖)^2)).add
    (Lp.memLp (freq v)).norm.integrable_sq).mono' (((hm.norm.pow_const 2).div continuous_norm.measurable).aestronglyMeasurable) hv.major

def diskCost (r : ℝ) := Real.sqrt (areaCost r ^ 2 * (∫ ξ, localKernel ξ) + 1)

theorem diskCost_pos (r : ℝ) : 0 < diskCost r := by
  have hp : 0 ≤ ∫ ξ, localKernel ξ := integral_nonneg local_nonneg
  unfold diskCost
  positivity

theorem Inside.spectral_bound (hv : Inside r v) (hu : Spectral v u) :
    ‖u‖ ≤ diskCost r * ‖v‖ := by
  have hp : 0 ≤ ∫ ξ, localKernel ξ := integral_nonneg local_nonneg
  apply le_of_sq_le_sq _ (mul_nonneg (diskCost_pos _).le (norm_nonneg _))
  have h₁ := local_int.const_mul ((areaCost r * ‖v‖)^2)
  have h₂ := (Lp.memLp (freq v)).norm.integrable_sq
  rw [hu.energy_eq]
  refine (integral_mono_ae hv.riesz_int (h₁.add h₂) ?_).trans ?_
  · filter_upwards [hv.major] with ξ he
    exact (le_abs_self _).trans he
  simp only [Pi.add_apply]
  rw [integral_add h₁ h₂,integral_const_mul,← energy,freq_norm,diskCost,mul_pow,mul_pow,
    Real.sq_sqrt (by positivity)]
  exact le_of_eq (by ring)

#print axioms Inside.l1
#print axioms Inside.uniform
#print axioms Inside.major
#print axioms Inside.riesz_int
#print axioms diskCost_pos
#print axioms Inside.spectral_bound
end Helmholtz.P1S5Gain
end
