import GePhaseNorm
import ContinuousBand

/-!
Lemma 5.4, lines 1607–1611. Classification A/C.
Two endpoint traces vanish on the diagonal. The full one-dimensional
integrals of their derivatives separately majorize |v|, which yields
a two-dimensional L¹ to L² estimate with no Poincaré input.
-/

noncomputable section
namespace Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

open Helmholtz.Simple.ContinuousBand

variable {L : ℝ} {w : Phase} {f g : ℝ → ℝ}

theorem flip_mass (hL : 0 ≤ L) (hw : Joint w) :
    boxMass L (opposite w) = boxMass L w := by
  have ht : Joint (opposite w) := hw.comp continuous_swap
  rw [← (box_eq ht hL).2,← (box_eq hw hL).2]
  exact integral_prod_swap (μ := edgeMeasure L) (ν := edgeMeasure L) (Function.uncurry w)

theorem section_nonneg (hL : 0 ≤ L) (hw : Joint w) (x : ℝ) :
    0 ≤ ∫ y in (0:ℝ)..L, |w x y| :=
  intervalIntegral.integral_nonneg hL (fun _ _ ↦ abs_nonneg _)

theorem partial_forward (hg : Continuous g)
    (hd : ∀ x, HasDerivAt f (g x) x) {a b : ℝ} (ha : a ∈ Icc 0 L)
    (hb : b ∈ Icc 0 L) (hab : a ≤ b) :
    |f b - f a| ≤ ∫ x in (0:ℝ)..L, |g x| := by
  have hc : ContinuousOn f (Icc a b) := fun t _ ↦
    (hd t).continuousAt.continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc
    (fun t _ ↦ hd t) (hg.intervalIntegrable (μ := volume) _ _)
  have h₁ : 0 ≤ ∫ x in (0:ℝ)..a, |g x| :=
    intervalIntegral.integral_nonneg ha.1 (fun _ _ ↦ abs_nonneg _)
  have h₂ : 0 ≤ ∫ x in b..L, |g x| :=
    intervalIntegral.integral_nonneg hb.2 (fun _ _ ↦ abs_nonneg _)
  have h₃ := intervalIntegral.integral_add_adjacent_intervals
    (hg.abs.intervalIntegrable (μ := volume) 0 a) (hg.abs.intervalIntegrable (μ := volume) a b)
  have h₄ := intervalIntegral.integral_add_adjacent_intervals
    (hg.abs.intervalIntegrable (μ := volume) 0 b) (hg.abs.intervalIntegrable (μ := volume) b L)
  rw [← he]
  have h₅ : |∫ x in a..b, g x| ≤ ∫ x in a..b, |g x| := by
    rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab]
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ := volume.restrict (Ioc a b)) g)
  linarith

theorem partial_interval (hg : Continuous g)
    (hd : ∀ x, HasDerivAt f (g x) x) {a b : ℝ}
    (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) :
    |f b - f a| ≤ ∫ x in (0:ℝ)..L, |g x| := by
  rcases le_total a b with h|h
  · exact partial_forward hg hd ha hb h
  · rw [abs_sub_comm]
    exact partial_forward hg hd hb ha h

def strip (w : Phase) (L x : ℝ) := ∫ y in (0:ℝ)..L, |second w x y|

theorem strip_cont (hL : 0 ≤ L) (hw : firstRegular w) :
    Continuous (strip w L) := joint_outer (joint_abs hw.2.2.1) hL

theorem strip_bound (hw : firstRegular w) (hz : ∀ s, w s s = 0)
    {x y : ℝ} (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L) :
    |w x y| ≤ strip w L x := by
  have h := partial_interval (f := w x) (joint_left hw.2.2.1 x)
    (fun t ↦ (hw.2.2.2.2 x t).hasDerivAt) hx hy
  rwa [hz,sub_zero] at h

theorem strips (hw : firstRegular w) (hz : ∀ s, w s s = 0)
    {x y : ℝ} (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L) :
    w x y ^ 2 ≤ strip w L x * strip (opposite w) L y := by
  have h₁ := strip_bound hw hz hx hy
  have h₂ := strip_bound hw.opposite hz hy hx
  rw [← sq_abs,pow_two]
  exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)

theorem product_mass (f g : ℝ → ℝ) (L : ℝ) :
    boxMass L (fun s t ↦ f s * g t) =
      (∫ s in (0:ℝ)..L, f s) * (∫ t in (0:ℝ)..L, g t) := by
  unfold boxMass
  simp_rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const]

theorem diagonal_energy (hL : 0 ≤ L) (hw : firstRegular w) (hz : ∀ s, w s s = 0) :
    energy L w ≤ oneNorm L (second w) * oneNorm L (tangent w) := by
  have h₁ := strip_cont hL hw
  have h₂ := strip_cont hL hw.opposite
  have hp : Joint (fun x y ↦ strip w L x * strip (opposite w) L y) :=
    (h₁.comp continuous_fst).mul (h₂.comp continuous_snd)
  have h := box_mono (joint_sq hw.1) hp hL (fun _ hx _ hy ↦ strips hw hz hx hy)
  rw [product_mass] at h
  change energy L w ≤ oneNorm L (second w) * boxMass L (opposite (absP (tangent w))) at h
  rwa [flip_mass hL (joint_abs hw.2.1)] at h

#print axioms flip_mass
#print axioms section_nonneg
#print axioms partial_forward
#print axioms partial_interval
#print axioms strip_cont
#print axioms strip_bound
#print axioms strips
#print axioms product_mass
#print axioms diagonal_energy
end Helmholtz.Simple.PhaseLift.Single
end
