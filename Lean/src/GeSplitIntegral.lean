import GeSineSplit

/-!
Lemma 5.4, lines 1605–1616. Classification C.
Retain the square of the optical gap in L¹, and use gap ≤ 2 for
the L² derivative. Both coordinate distributions are classical
derivatives, so there is no unexplained seam term in the split.
-/

noncomputable section
namespace Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

variable {L k M P : ℝ} {w q : Phase}

def gapMass (L k : ℝ) (w : Phase) := boxMass L (discrepancy (scaled k w))

theorem gap_joint (k : ℝ) (hw : Joint w) : Joint (discrepancy (scaled k w)) :=
  discrepancy_cont (continuous_const.mul hw)

theorem gapMass_nonneg (hL : 0 ≤ L) (hw : Joint w) (k : ℝ) :
    0 ≤ gapMass L k w :=
  box_nonneg hL (gap_joint k hw) (fun _ _ ↦ sq_nonneg _)

theorem lift_energy (hL : 0 ≤ L) (hk : 0 < k) (hw : Joint w) :
    energy L (lifted k w) ≤ (k⁻¹)^2 * gapMass L k w := by
  rw [gapMass,← box_scale]
  refine box_mono (joint_sq (lift_cont hw k)) ?_ hL ?_
  · exact (continuous_const (y := (k⁻¹)^2)).mul (gap_joint k hw)
  intro x _ y _
  simp only [sqP,lifted,discrepancy,scaled]
  rw [div_eq_mul_inv,mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) (sine_bound (k*w x y)) 2) (sq_nonneg _)

theorem lift_bound (hL : 0 ≤ L) (hk : 0 < k) (hw : Joint w)
    (hP : 0 ≤ P) (h : gapMass L k w ≤ P^2) :
    twoNorm L (lifted k w) ≤ P/k := by
  have he := (lift_energy hL hk hw).trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  apply Real.sqrt_le_iff.mpr
  refine ⟨div_nonneg hP hk.le,he.trans_eq ?_⟩
  rw [div_eq_mul_inv,mul_pow,mul_comm]

theorem split_one (hL : 0 ≤ L) (hw : Joint w) (hq : Joint q)
    (hh : ∀ x y, |q x y| ≤ M) (k : ℝ) :
    oneNorm L (fun x y ↦ factor k w x y * q x y) ≤ (M/2) * gapMass L k w := by
  rw [gapMass,← box_scale]
  have hp : Joint (fun x y ↦ factor k w x y * q x y) := (factor_cont hw k).mul hq
  refine box_mono (joint_abs hp) ?_ hL ?_
  · exact (continuous_const (y := M/2)).mul (gap_joint k hw)
  intro x _ y _
  simp only [absP,factor,abs_mul,abs_of_nonneg (by positivity : 0 ≤ gap (k*w x y)^2/2),
    discrepancy,scaled]
  nlinarith [mul_le_mul_of_nonneg_left (hh x y) (sq_nonneg (gap (k*w x y)))]

theorem split_two (hL : 0 ≤ L) (hw : Joint w) (hq : Joint q)
    (hh : ∀ x y, |q x y| ≤ M) (k : ℝ) :
    energy L (fun x y ↦ factor k w x y * q x y) ≤ M^2 * gapMass L k w := by
  rw [gapMass,← box_scale]
  have hp : Joint (fun x y ↦ factor k w x y * q x y) := (factor_cont hw k).mul hq
  refine box_mono (joint_sq hp) ?_ hL ?_
  · exact (continuous_const (y := M^2)).mul (gap_joint k hw)
  intro x _ y _
  have hf : 0 ≤ factor k w x y := by unfold factor; positivity
  have hg := gap_nonneg (k*w x y)
  have hf₁ : factor k w x y ≤ gap (k*w x y) := by
    unfold factor
    nlinarith [mul_le_mul_of_nonneg_left (gap_limit (k*w x y)) hg]
  have hu := mul_le_mul (hh x y) hf₁ hf ((abs_nonneg _).trans (hh x y))
  have hv := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hf) hu 2
  rw [mul_pow,sq_abs,mul_pow] at hv
  simp only [sqP,discrepancy,scaled,mul_pow]
  exact (mul_comm _ _).trans_le hv

theorem grad_sum (w : Phase) (x y : ℝ) :
    gradSize w x y ≤ |tangent w x y| + |second w x y| := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  nlinarith [sq_abs (tangent w x y), sq_abs (second w x y),
    mul_nonneg (abs_nonneg (tangent w x y)) (abs_nonneg (second w x y))]

theorem gradient_sum (hL : 0 ≤ L) (hw : firstRegular w) :
    gradientOne L w ≤ oneNorm L (tangent w) + oneNorm L (second w) := by
  rw [oneNorm,oneNorm,← box_add (joint_abs hw.2.1) (joint_abs hw.2.2.1) hL]
  exact box_mono hw.gradient ((joint_abs hw.2.1).add (joint_abs hw.2.2.1)) hL
    (fun x _ y _ ↦ grad_sum w x y)

#print axioms gap_joint
#print axioms gapMass_nonneg
#print axioms lift_energy
#print axioms lift_bound
#print axioms split_one
#print axioms split_two
#print axioms grad_sum
#print axioms gradient_sum
end Helmholtz.Simple.PhaseLift.Single
end
