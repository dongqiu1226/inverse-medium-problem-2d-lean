import GeArcExpansion

/-!
Lemma 5.6, lines 1744–1747, 1811 and 1831–1841. Classification C.
The powers are real exponents and include the junction s = 1.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

def width (L : ℝ) := L^(-(1:ℝ)/2)
def quart (L : ℝ) := L^(-(1:ℝ)/4)
def excursion (s : ℝ) := min (s^((1:ℝ)/3)) (s^(-(1:ℝ)/3))
def loss (L s : ℝ) := quart L + excursion s

variable {L s ρ : ℝ}

theorem width_pos (hL : 0 < L) : 0 < width L := Real.rpow_pos_of_pos hL _
theorem quart_pos (hL : 0 < L) : 0 < quart L := Real.rpow_pos_of_pos hL _
theorem excursion_pos (hs : 0 < s) : 0 < excursion s :=
  lt_min (Real.rpow_pos_of_pos hs _) (Real.rpow_pos_of_pos hs _)

theorem width_sqrt (hL : 0 < L) : Real.sqrt L * width L = 1 := by
  rw [width,Real.sqrt_eq_rpow,← Real.rpow_add hL]
  norm_num

theorem width_scale (hL : 0 < L) : L * width L ^ 2 = 1 := by
  rw [width,← Real.rpow_two,← Real.rpow_mul hL.le,
    show -(1:ℝ)/2 * 2 = -(1:ℝ) by norm_num,Real.rpow_neg hL.le,
    Real.rpow_one,mul_inv_cancel₀ hL.ne']

theorem width_square (hL : 0 < L) : width L = quart L ^ 2 := by
  rw [quart,width,← Real.rpow_two,← Real.rpow_mul hL.le]
  norm_num

theorem powers_one (hL : 1 ≤ L) : width L ≤ quart L ∧ quart L ≤ 1 := by
  constructor
  · exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num : -(1:ℝ)/2 ≤ -(1:ℝ)/4)
  · simpa [quart] using Real.rpow_le_rpow_of_exponent_le hL (by norm_num : -(1:ℝ)/4 ≤ 0)

theorem loss_bounds (hL : 1 ≤ L) (hs : 0 < s) :
    width L ≤ loss L s ∧ quart L ≤ loss L s ∧ excursion s ≤ loss L s ∧
    loss L s ≤ 2 := by
  have hh := quart_pos (zero_lt_one.trans_le hL)
  have hx := excursion_pos hs
  have hc : excursion s ≤ 1 := by
    rcases le_total 1 s with hu|hu
    · exact (min_le_right _ _).trans (by
        simpa using Real.rpow_le_rpow_of_exponent_le hu (by norm_num : -(1:ℝ)/3 ≤ 0))
    · exact (min_le_left _ _).trans (by
        simpa using Real.rpow_le_rpow_of_exponent_ge hs hu (by norm_num : (0:ℝ) ≤ 1/3))
  unfold loss
  exact ⟨(powers_one hL).1.trans (le_add_of_nonneg_right hx.le),
    le_add_of_nonneg_right hx.le,le_add_of_nonneg_left hh.le,
    by linarith only [hc,(powers_one hL).2]⟩

theorem large_scale (hs : 1 ≤ s) (hL : 0 < L) (he : s = ρ*Real.sqrt L) :
    width s ≤ 1 ∧ width s ≤ excursion s ∧ width L = width s ^ 2 * ρ := by
  refine ⟨(powers_one hs).1.trans (powers_one hs).2,le_min
    (Real.rpow_le_rpow_of_exponent_le hs (by norm_num : -(1:ℝ)/2 ≤ 1/3))
    (Real.rpow_le_rpow_of_exponent_le hs (by norm_num : -(1:ℝ)/2 ≤ -1/3)),?_⟩
  have hx : s*width L = ρ := by rw [he,mul_assoc,width_sqrt hL,mul_one]
  calc
    _ = (s*width s^2)*width L := by rw [width_scale (zero_lt_one.trans_le hs),one_mul]
    _ = _ := by rw [← hx]; ring

theorem small_scale (hs : 0 < s) (hs₁ : s ≤ 1) (hL : 0 < L)
    (he : s = ρ*Real.sqrt L) :
    excursion s ≤ 1 ∧ ρ = excursion s ^ 3 * width L ∧ ρ ≤ width L := by
  have hh : excursion s = s^((1:ℝ)/3) :=
    min_eq_left (Real.rpow_le_rpow_of_exponent_ge hs hs₁ (by norm_num))
  have hx : s*width L = ρ := by rw [he,mul_assoc,width_sqrt hL,mul_one]
  rw [hh]
  refine ⟨?_,?_,hx.symm.le.trans (mul_le_of_le_one_left (width_pos hL).le hs₁)⟩
  · simpa using Real.rpow_le_rpow_of_exponent_ge hs hs₁ (by norm_num : (0:ℝ) ≤ 1/3)
  · rw [← Real.rpow_natCast,← Real.rpow_mul hs.le,
      show (1:ℝ)/3 * (↑(3:ℕ):ℝ) = 1 by norm_num,Real.rpow_one,hx]

#print axioms width_pos
#print axioms quart_pos
#print axioms excursion_pos
#print axioms width_sqrt
#print axioms width_scale
#print axioms width_square
#print axioms powers_one
#print axioms loss_bounds
#print axioms large_scale
#print axioms small_scale
end Helmholtz.Simple.FiniteMorse.RealArc
end
