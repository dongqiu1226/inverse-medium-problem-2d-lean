import GeClipBranches

/-!
Lemma 5.4, lines 1585–1617. Classification C.
Only the scalar phase discrepancy, the diagonal condition and the
ordinary interpolation inequality enter this estimate. The constant
is displayed with all dependencies.
-/

noncomputable section
namespace Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

variable {m A L D k : ℝ} {w : Phase}

theorem large_split (hL : 0 ≤ L) (ha : 0 < A) (hD : 0 < D) (hk : 0 < k)
    (hm : 5 ≤ m) (hw : firstRegular w) (hz : ∀ t, w t t = 0)
    (hg : gradientLe w (envelopeG A m L w)) (hp : gapMass L k w ≤ (A*D)^2)
    (he : 4*A*D/k < twoNorm L w) :
    twoNorm L w ≤ splitCost m A L * (D/k + D^(m+1)) ∧
      SplitAt L k D m (splitCost m A L) w := by
  have hY := large_y hL ha hD hk hm hw hz hg hp he
  have hG : envelopeG A m L w ≤ gradCost m A * D^(m-1) :=
    phase_gradient hm ha hD (two_nonneg _ _) hY
  have hP := mul_pos ha hD
  have hM : 0 ≤ envelopeG A m L w :=
    mul_nonneg ha.le (Real.rpow_nonneg (two_nonneg _ _) _)
  obtain ⟨hc,hu,hv,h₁,h₂⟩ := cost_bounds hL ha m
  have h₃ := gapMass_nonneg hL hw.1 k
  obtain ⟨hr,hs⟩ := rpow_split m hD
  constructor
  · refine hY.trans ?_
    rw [mul_add]
    exact (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ D^(m+1))).trans
      (le_add_of_nonneg_left (by positivity))
  refine ⟨lifted k w,leftOver k w,split_identity k w,lift_cont hw.1 k,
    split_regular hk hw,Or.inr ⟨rfl,rfl⟩,?_,?_,?_⟩
  · have hu' : A ≤ splitCost m A L := by linarith
    exact (lift_bound hL hk hw.1 hP.le hp).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu' hD.le) hk.le)
  · have h₄ := clipped_l2 hL hk hw hz hg
    have h₅ := clipped_grad hL hk hw hg
    have h₆ := mul_le_mul hG hp h₃ (hM.trans hG)
    calc
      _ ≤ 2 * (envelopeG A m L w * gapMass L k w) := by
        nlinarith only [h₄,h₅,mul_nonneg hM h₃]
      _ ≤ 2 * (gradCost m A * D^(m-1) * (A*D)^2) :=
        mul_le_mul_of_nonneg_left h₆ (by norm_num)
      _ = 2*gradCost m A*A^2 * D^(m+1) := by rw [← hr]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (by positivity)
  · have h₄ := clipped_h1 hL hk hM hw hz hg hP.le hp
    calc
      _ ≤ (L+2)*envelopeG A m L w*(A*D) := h₄
      _ ≤ (L+2)*(gradCost m A * D^(m-1))*(A*D) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG (by positivity)) hP.le
      _ = (L+2)*gradCost m A*A * D^m := by rw [← hs]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (by positivity)

theorem split_phase (hL : 0 ≤ L) (ha : 0 < A) (hD : 0 < D) (hk : 0 < k)
    (hm : 5 ≤ m) (hw : firstRegular w) (hz : ∀ t, w t t = 0)
    (hg : gradientLe w (envelopeG A m L w)) (hp : gapMass L k w ≤ (A*D)^2) :
    twoNorm L w ≤ splitCost m A L * (D/k + D^(m+1)) ∧
      SplitAt L k D m (splitCost m A L) w := by
  rcases le_or_gt (twoNorm L w) (4*A*D/k) with he|he
  · exact small_branch hL ha hD hk hw.1 he m
  · exact large_split hL ha hD hk hm hw hz hg hp he

#print axioms large_split
#print axioms split_phase
end Helmholtz.Simple.PhaseLift.Single
end
