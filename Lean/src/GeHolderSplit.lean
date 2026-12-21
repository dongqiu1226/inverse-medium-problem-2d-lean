import GeGradientBound

/-!
Lemma 5.4, lines 1585–1617. Classification C.
All interpolation inputs are eliminated. The only phase information
from scattering is its measured exponential discrepancy. Even a
vanishing discrepancy is covered without division by Y.
-/

noncomputable section
namespace Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

def phaseUniform (n : ℕ) (β L H W C : ℝ) := C + gradientConstant n β L H W

variable {w : Phase} {n : ℕ} {L H W M C β k D : ℝ}

theorem holder_split (hL : 0 < L) (hβ : 0 < β) (hH : 0 ≤ H)
    (hW : 0 ≤ W) (hm : 5 ≤ order n β) (hc : Regular w M)
    (hw : HolderTop w (n+1) β H) (hp : periodic2 w L)
    (hb : ∀ x y, |w x y| ≤ W) (hz : ∀ s, w s s = 0)
    (hC : 0 ≤ C) (hD : 0 < D) (hk : 0 < k) (hg : gapMass L k w ≤ (C*D)^2) :
    let S := splitCost (order n β) (phaseUniform n β L H W C) L
    0 < S ∧ twoNorm L w ≤ S * (D/k + D^(order n β + 1)) ∧
      SplitAt L k D (order n β) S w := by
  let A := phaseUniform n β L H W C
  have h₀ := gradientConstant_pos n β H hL hW
  have ha : 0 < A := add_pos_of_nonneg_of_pos hC h₀
  have h₁ : C ≤ A := le_add_of_nonneg_right h₀.le
  have h₂ : gradientConstant n β L H W ≤ A := le_add_of_nonneg_left hC
  have h₃ := regular_first hc
  refine ⟨(cost_bounds hL.le ha (order n β)).1,?_⟩
  rcases le_or_gt (twoNorm L w) (4*A*D/k) with he|he
  · exact small_branch hL.le ha hD hk h₃.1 he (order n β)
  have hy := (show 0 < 4*A*D/k by positivity).trans he
  have h₄ := gradient_interpolation hL hβ hH hW hm hc hw hp hb hy
  have h₅ : gradientLe w (envelopeG A (order n β) L w) := by
    have ht := mul_le_mul_of_nonneg_right h₂
      (Real.rpow_nonneg hy.le (gradExponent (order n β)))
    exact fun x y ↦ ⟨(h₄ x y).1.trans ht,(h₄ x y).2.trans ht⟩
  have h₆ := hg.trans (pow_le_pow_left₀ (mul_nonneg hC hD.le)
    (mul_le_mul_of_nonneg_right h₁ hD.le) 2)
  exact large_split hL.le ha hD hk hm h₃ hz h₅ h₆ he

#print axioms holder_split
end Helmholtz.Simple.PhaseLift.Single
end
