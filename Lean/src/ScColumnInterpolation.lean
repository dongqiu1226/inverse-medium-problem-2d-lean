import ScRowMass

/-!
Lemma 4.7, lines 1127–1134. Split |v|² at S²h⁻³ᐟ⁴.
On the lower part use the L² column estimate. On the upper
part use the row estimate and |v|^(8/3). This derives the
h^(1/8) gain directly without a separate interpolation input.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open ContinuousLinearMap


def budget83 (v : Signal) (S : ℝ) : Prop :=
  ‖v‖ ≤ S ∧ Integrable (fun x ↦ ‖v x‖^(8/3:ℝ)) ∧
    (∫ x, ‖v x‖^(8/3:ℝ)) ≤ S^(8/3:ℝ)

def sliceLevel (h S : ℝ) := S^2*h^(-3/4:ℝ)
def highFactor (h S : ℝ) := S^(-2/3:ℝ)*h^(1/4:ℝ)

variable {h S C x y Z : ℝ} {v : Signal} {r : RowFamily}

theorem concentration_upper (hh : 0 < h) (hs : 0 < S) (hx : 0 ≤ x)
    (hlarge : sliceLevel h S ≤ x^2) : x^2 ≤ highFactor h S * x^(8/3:ℝ) := by
  have h1 : 0 < sliceLevel h S := by unfold sliceLevel; positivity
  have h2 := Real.rpow_le_rpow h1.le hlarge (by norm_num : (0:ℝ) ≤ 1/3)
  have h3 : highFactor h S * (sliceLevel h S)^(1/3:ℝ) = 1 := by
    unfold highFactor sliceLevel
    rw [Real.mul_rpow (sq_nonneg _) (by positivity),← Real.rpow_natCast,
      ← Real.rpow_mul hs.le,← Real.rpow_mul hh.le,
      mul_mul_mul_comm,← Real.rpow_add hs,← Real.rpow_add hh]
    norm_num
  have h4 : 1 ≤ highFactor h S*(x^2)^(1/3:ℝ) := by
    exact h3.ge.trans (mul_le_mul_of_nonneg_left h2 (by unfold highFactor; positivity))
  refine (le_mul_of_one_le_left (sq_nonneg _) h4).trans_eq ?_
  rw [mul_assoc,← Real.rpow_natCast,← Real.rpow_mul hx]
  have hp : 0 < x := lt_of_le_of_ne hx (by
    intro h0
    have h := h1.trans_le hlarge
    rw [← h0] at h
    norm_num at h)
  rw [← Real.rpow_add hp]
  norm_num

theorem concentration_split (hh : 0 < h) (hs : 0 < S) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hz : y ≤ Z) :
    (x*y)^2 ≤ sliceLevel h S*y^2 + (highFactor h S * Z^2)*x^(8/3:ℝ) := by
  rw [mul_pow]
  by_cases h : x^2 ≤ sliceLevel h S
  · exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans
      (le_add_of_nonneg_right (by unfold highFactor; positivity))
  have h1 := concentration_upper hh hs hx (le_of_not_ge h)
  have h2 := pow_le_pow_left₀ hy hz 2
  have h3 := mul_le_mul h1 h2 (sq_nonneg y) ((sq_nonneg _).trans h1)
  rw [mul_right_comm] at h3
  exact h3.trans (le_add_of_nonneg_left (by unfold sliceLevel; positivity))

theorem concentration_total (hh : 0 < h) (hs : 0 < S) (C z : ℝ) :
    sliceLevel h S * ((C*h^(1/2:ℝ))^2 * z^2) +
      (highFactor h S * (z*C)^2)*S^(8/3:ℝ) =
    (Real.sqrt 2*C*S*h^(1/8:ℝ))^2 * z^2 := by
  have h1 : h^(-3/4:ℝ)*(h^(1/2:ℝ))^2 = h^(1/4:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hh.le,← Real.rpow_add hh]
    norm_num
  have h2 : S^(-2/3:ℝ)*S^(8/3:ℝ) = S^2 := by
    rw [← Real.rpow_add hs]
    norm_num
  have h3 : (h^(1/8:ℝ))^2 = h^(1/4:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hh.le]
    norm_num
  unfold sliceLevel highFactor
  rw [mul_pow,mul_pow,mul_pow,mul_pow,mul_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),h3]
  linear_combination S^2*C^2*z^2*h1 + h^(1/4:ℝ)*z^2*C^2*h2


theorem tested_column_positive (hh : 0 < h) (hs : 0 < S) (hc : 0 ≤ C)
    (hr : AEStronglyMeasurable r volume) (hrow : ∀ᵐ x ∂(volume : Measure Plane), ‖r x‖ ≤ C)
    (hcol : ColumnBound r (C*h^(1/2:ℝ))) (hv : budget83 v S) :
    ColumnBound (multiplyRow v r) (Real.sqrt 2*C*S*h^(1/8:ℝ)) := by
  intro g
  have hi := column_integrable (multiply_size hr hc hrow v).1 g
  obtain ⟨hg,hg'⟩ := hcol g
  have hu := hv.2.1.const_mul (highFactor h S * (‖g‖*C)^2)
  have hl := hg.const_mul (sliceLevel h S)
  refine ⟨hi,(integral_mono_ae hi (hl.add hu) ?_).trans ?_⟩
  · filter_upwards [hrow] with x hx
    rw [multiplyRow,inner_smul_right,norm_mul]
    exact concentration_split hh hs (norm_nonneg _) (norm_nonneg _)
      ((norm_inner_le_norm g (r x)).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _)))
  simp only [Pi.add_apply]
  rw [integral_add hl hu,integral_const_mul,integral_const_mul]
  exact (add_le_add
    (mul_le_mul_of_nonneg_left hg' (by unfold sliceLevel; positivity))
    (mul_le_mul_of_nonneg_left hv.2.2 (by unfold highFactor; positivity))).trans_eq
      (concentration_total hh hs C ‖g‖)

theorem tested_column (hh : 0 < h) (hc : 0 ≤ C)
    (hr : AEStronglyMeasurable r volume) (hrow : ∀ᵐ x ∂(volume : Measure Plane), ‖r x‖ ≤ C)
    (hcol : ColumnBound r (C*h^(1/2:ℝ))) (hv : budget83 v S) :
    ColumnBound (multiplyRow v r) (Real.sqrt 2*C*S*h^(1/8:ℝ)) := by
  rcases ((norm_nonneg _).trans hv.1).eq_or_lt with h | hs
  · have hz : v = 0 := norm_le_zero_iff.mp (hv.1.trans h.ge)
    intro g
    have he : (fun x ↦ ‖inner ℂ g (multiplyRow v r x)‖^2) =ᵐ[volume]
        (fun _ ↦ (0:ℝ)) := by
      rw [hz]
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Plane)] with x hx
      simp [multiplyRow,hx]
    have hzero : Integrable (fun _ : Plane ↦ (0:ℝ)) := by simp
    refine ⟨hzero.congr he.symm,?_⟩
    rw [integral_congr_ae he,integral_zero]
    positivity
  exact tested_column_positive hh hs hc hr hrow hcol hv

#print axioms concentration_upper
#print axioms concentration_split
#print axioms concentration_total
#print axioms tested_column_positive
#print axioms tested_column

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
