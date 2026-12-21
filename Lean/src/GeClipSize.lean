import GeSplitIntegral

/-!
Lemma 5.4, lines 1606–1617. Classification C.
The universal upper bound on the gap gives min(P²,4L²) ≤ 2LP.
This treats all P ≥ 0 at once and keeps the H¹ exponent independent
of whether the measured error is above or below one.
-/

noncomputable section
namespace Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

variable {L k M P : ℝ} {w : Phase}

theorem gap_global (hL : 0 ≤ L) (hw : Joint w) (k : ℝ) :
    gapMass L k w ≤ (2*L)^2 := by
  have h : gapMass L k w ≤ boxMass L (fun _ _ ↦ 4) := by
    apply box_mono (gap_joint k hw) continuous_const hL
    intro s _ t _
    have hg := pow_le_pow_left₀ (gap_nonneg _) (gap_limit (k*w s t)) 2
    norm_num [discrepancy,scaled] at hg ⊢
    exact hg
  rw [box_const] at h
  exact h.trans_eq (by ring)

theorem gap_linear (hL : 0 ≤ L) (hP : 0 ≤ P) (hw : Joint w)
    (h : gapMass L k w ≤ P^2) : gapMass L k w ≤ 2*L*P := by
  rcases le_total P (2*L) with he|he
  · nlinarith [mul_le_mul_of_nonneg_right he hP]
  · exact (gap_global hL hw k).trans
      (by nlinarith [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*L)])

theorem component_one (hL : 0 ≤ L) (hk : 0 < k)
    (hw : firstRegular w) (hg : gradientLe w M) :
    let v := leftOver k w
    oneNorm L (tangent v) ≤ (M/2)*gapMass L k w ∧
      oneNorm L (second v) ≤ (M/2)*gapMass L k w := by
  dsimp only
  rw [tangent_split hk hw,second_split hk hw]
  exact ⟨split_one hL hw.1 hw.2.1 (fun x y ↦ (hg x y).1) k,
    split_one hL hw.1 hw.2.2.1 (fun x y ↦ (hg x y).2) k⟩

theorem clipped_l2 (hL : 0 ≤ L) (hk : 0 < k)
    (hw : firstRegular w) (hz : ∀ s, w s s = 0) (hg : gradientLe w M) :
    twoNorm L (leftOver k w) ≤ (M/2)*gapMass L k w := by
  have hv := split_regular hk hw
  obtain ⟨ha,hb⟩ := component_one hL hk hw hg
  have h₀ := one_nonneg hL hv.2.1
  have h₁ := one_nonneg hL hv.2.2.1
  apply Real.sqrt_le_iff.mpr
  refine ⟨h₀.trans ha,?_⟩
  rw [pow_two]
  exact (diagonal_energy hL hv (split_zero k hz)).trans
    (mul_le_mul hb ha h₀ (h₁.trans hb))

theorem clipped_grad (hL : 0 ≤ L) (hk : 0 < k)
    (hw : firstRegular w) (hg : gradientLe w M) :
    gradientOne L (leftOver k w) ≤ M*gapMass L k w := by
  obtain ⟨ha,hb⟩ := component_one hL hk hw hg
  exact (gradient_sum hL (split_regular hk hw)).trans ((add_le_add ha hb).trans_eq (by ring))

theorem clipped_h1 (hL : 0 ≤ L) (hk : 0 < k) (hM : 0 ≤ M)
    (hw : firstRegular w) (hz : ∀ s, w s s = 0) (hg : gradientLe w M)
    (hP : 0 ≤ P) (h : gapMass L k w ≤ P^2) :
    sobOne L (leftOver k w) ≤ (L+2)*M*P := by
  have hv := split_regular hk hw
  have h₁ := (clipped_l2 hL hk hw hz hg).trans
    (mul_le_mul_of_nonneg_left (gap_linear hL hP hw.1 h) (by positivity))
  have h₂ := pow_le_pow_left₀ (two_nonneg _ _) h₁ 2
  rw [two_sq hL hv.1] at h₂
  have h₃ := (split_two hL hw.1 hw.2.1 (fun x y ↦ (hg x y).1) k).trans
    (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  have h₄ := (split_two hL hw.1 hw.2.2.1 (fun x y ↦ (hg x y).2) k).trans
    (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [tangent_split hk hw,second_split hk hw]
  refine (add_le_add (add_le_add h₂ h₃) h₄).trans ?_
  nlinarith [show 0 ≤ L*M^2*P^2 by positivity,show 0 ≤ M^2*P^2 by positivity]

#print axioms gap_global
#print axioms gap_linear
#print axioms component_one
#print axioms clipped_l2
#print axioms clipped_grad
#print axioms clipped_h1
end Helmholtz.Simple.PhaseLift.Single
end
