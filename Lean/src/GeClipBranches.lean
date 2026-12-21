import GeClipPower

/-!
Lemma 5.4, lines 1585–1617. Classification C.
Both branches provide actual phases and their inhomogeneous H¹ norm.
The permitted alternatives are exactly the sine split and the trivial
split. Any symmetry or periodicity of w can thus be preserved.
-/

noncomputable section
namespace Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

def SplitAt (L k D m C : ℝ) (w : Phase) : Prop :=
  ∃ u v : Phase, w = u+v ∧ Joint u ∧ firstRegular v ∧
    ((u = w ∧ v = 0) ∨ (u = lifted k w ∧ v = leftOver k w)) ∧
    twoNorm L u ≤ C*D/k ∧
    twoNorm L v + gradientOne L v ≤ C*D^(m+1) ∧
    sobOne L v ≤ C*D^m

variable {m A L D k : ℝ} {w : Phase}

theorem regular_zero : firstRegular (0 : Phase) := by
  have ht : tangent 0 = (0:Phase) := by funext x y; simp [tangent]
  have hs : second 0 = (0:Phase) := by funext x y; simp [second]
  refine ⟨continuous_const,?_,?_,?_,?_⟩
  · rw [ht]; exact continuous_const
  · rw [hs]; exact continuous_const
  · exact fun _ _ ↦ differentiableAt_const _
  · exact fun _ _ ↦ differentiableAt_const _

theorem zero_norms (L : ℝ) :
    twoNorm L 0 = 0 ∧ gradientOne L 0 = 0 ∧ sobOne L 0 = 0 := by
  simp [twoNorm,gradientOne,sobOne,energy,boxMass,gradSize,tangent,second]

theorem small_branch (hL : 0 ≤ L) (ha : 0 < A) (hD : 0 < D) (hk : 0 < k)
    (hw : Joint w) (he : twoNorm L w ≤ 4*A*D/k) (m : ℝ) :
    twoNorm L w ≤ splitCost m A L * (D/k + D^(m+1)) ∧
      SplitAt L k D m (splitCost m A L) w := by
  obtain ⟨hc,h₁,_⟩ := cost_bounds hL ha m
  have h₂ := he.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₁ hD.le) hk.le)
  constructor
  · exact h₂.trans (by
      rw [mul_add,← mul_div_assoc]
      exact le_add_of_nonneg_right (by positivity))
  · obtain ⟨hu,hv,ht⟩ := zero_norms L
    refine ⟨w,0,(add_zero _).symm,hw,regular_zero,Or.inl ⟨rfl,rfl⟩,h₂,?_,?_⟩
    · rw [hu,hv,add_zero]
      positivity
    · rw [ht]
      positivity

def envelopeG (A m L : ℝ) (w : Phase) := A*(twoNorm L w)^(gradExponent m)

theorem large_y (hL : 0 ≤ L) (ha : 0 < A) (hD : 0 < D) (hk : 0 < k)
    (hm : 5 ≤ m) (hw : firstRegular w) (hz : ∀ t, w t t = 0)
    (hg : gradientLe w (envelopeG A m L w)) (hp : gapMass L k w ≤ (A*D)^2)
    (he : 4*A*D/k < twoNorm L w) :
    twoNorm L w ≤ splitPower m A * D^(m+1) := by
  have hu := lift_bound hL hk hw.1 (mul_pos ha hD).le hp
  have hv := clipped_l2 hL hk hw hz hg
  have hY : 0 < twoNorm L w := (show 0 < 4*A*D/k by positivity).trans he
  have hG : 0 ≤ envelopeG A m L w := mul_nonneg ha.le (Real.rpow_nonneg hY.le _)
  have ht := hv.trans (mul_le_mul_of_nonneg_left hp (by positivity))
  have hw₀ : twoNorm L w ≤ 2 * (twoNorm L (lifted k w) + twoNorm L (leftOver k w)) :=
    (congrArg (twoNorm L) (split_identity k w)).trans_le
      (two_add hL (lift_cont hw.1 k) (split_regular hk hw).1)
  have h₁ : twoNorm L w ≤ 4 * twoNorm L (leftOver k w) := by
    rw [show 4*A*D/k = 4*(A*D/k) by ring] at he
    linarith
  apply phase_power hm ha hD hY
  refine h₁.trans ((mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_)
  unfold envelopeG
  ring

#print axioms regular_zero
#print axioms zero_norms
#print axioms small_branch
#print axioms large_y
end Helmholtz.Simple.PhaseLift.Single
end
