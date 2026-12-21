import GeGradientEnergy

/-!
Section 5, lines 1548–1555. Classification C.
The local radius is a fixed multiple of Y^(1/(m+1)), with the
multiplicative constant chosen once on the full bounded family.
This avoids any large-data hypothesis on the interpolation scale.
-/

noncomputable section
namespace Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

def spatialRadius (m Y : ℝ) := Y^((m+1)⁻¹)
def spatialDivider (n : ℕ) (L W : ℝ) := 1 + 2^(n+1) * (1+L*W) / L

variable {m Y L W : ℝ} {w : Phase}

theorem amplitude_bound (hL : 0 ≤ L) (hW : 0 ≤ W) (hw : Joint w)
    (hb : ∀ x y, |w x y| ≤ W) : twoNorm L w ≤ L*W := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg hL hW,?_⟩
  rw [mul_pow,← box_const]
  apply box_mono (joint_sq hw) continuous_const hL
  intro x _ y _
  simpa [sqP,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb x y) 2

theorem radius_pos (m : ℝ) (hy : 0 < Y) : 0 < spatialRadius m Y :=
  Real.rpow_pos_of_pos hy _

theorem divider_lower (n : ℕ) (hL : 0 < L) (hW : 0 ≤ W) :
    1 ≤ spatialDivider n L W := by
  unfold spatialDivider
  exact le_add_of_nonneg_right (by positivity)

theorem radius_value (hm : 5 ≤ m) (hy : 0 < Y) :
    spatialRadius m Y * (spatialRadius m Y)^m = Y := by
  have h₁ := radius_pos m hy
  calc
    _ = (spatialRadius m Y)^((1:ℝ)+m) := by rw [Real.rpow_add h₁,Real.rpow_one]
    _ = Y := by
      unfold spatialRadius
      rw [← Real.rpow_mul hy.le,add_comm 1 m,inv_mul_cancel₀ (by linarith),Real.rpow_one]

theorem radius_gradient (hm : 5 ≤ m) (hy : 0 < Y) :
    (spatialRadius m Y)^2 * Y^(gradExponent m) = Y := by
  have h₀ : 0 < m+1 := by linarith
  have he : (m+1)⁻¹ * 2 + gradExponent m = 1 := by
    unfold gradExponent
    field_simp
    ring
  unfold spatialRadius
  rw [← Real.rpow_two,← Real.rpow_mul hy.le,← Real.rpow_add hy,he,Real.rpow_one]

theorem radius_upper (hm : 5 ≤ m) (hy : 0 < Y) : spatialRadius m Y ≤ 1+Y := by
  have hp : 0 < m+1 := by linarith
  have he : (m+1)⁻¹ ≤ 1 := (inv_le_one_of_one_le₀ (by linarith))
  unfold spatialRadius
  rcases le_total Y 1 with h|h
  · exact (Real.rpow_le_one hy.le h (inv_pos.mpr hp).le).trans
      (le_add_of_nonneg_right hy.le)
  · have hu := Real.rpow_le_rpow_of_exponent_le h he
    rw [Real.rpow_one] at hu
    exact hu.trans (le_add_of_nonneg_left zero_le_one)

theorem local_radius (hm : 5 ≤ m) (hy : 0 < Y)
    (hL : 0 < L) (hW : 0 ≤ W) (he : Y ≤ L*W) (n : ℕ) :
    let r := spatialRadius m Y / spatialDivider n L W
    0 < r ∧ 2^(n+1)*r ≤ L ∧ r*r^m ≤ Y := by
  let R := spatialDivider n L W
  let q := spatialRadius m Y
  have hR : 1 ≤ R := divider_lower n hL hW
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hq : 0 < q := radius_pos m hy
  have hu : q ≤ 1+L*W := (radius_upper hm hy).trans (by linarith)
  have ht : q/R ≤ q := div_le_self hq.le hR
  have ht₀ := div_pos hq hR₀
  refine ⟨ht₀,?_,?_⟩
  · change 2^(n+1)*(q/R) ≤ L
    rw [← mul_div_assoc,div_le_iff₀ hR₀]
    refine (mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ)≤2^(n+1))).trans ?_
    unfold R spatialDivider
    rw [mul_add L,mul_div_cancel₀ _ hL.ne',mul_one]
    exact le_add_of_nonneg_left hL.le
  · exact (mul_le_mul ht (Real.rpow_le_rpow ht₀.le ht (by linarith))
      (by positivity) hq.le).trans_eq (radius_value hm hy)

#print axioms amplitude_bound
#print axioms radius_pos
#print axioms divider_lower
#print axioms radius_value
#print axioms radius_gradient
#print axioms radius_upper
#print axioms local_radius
end Helmholtz.Simple.PhaseLift.Single
end
