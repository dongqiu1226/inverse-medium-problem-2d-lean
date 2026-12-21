import GeArcCouple

/-!
Lemma 5.6, lines 1780–1786 and 1827–1829. Classification C.
A common positive lower bound on the two denominators is retained.
The estimates are valid even at zero separation.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

def reciprocalCost (M a : ℝ) := 1/a + M/a^2
def sqrtCost (M a : ℝ) := Real.sqrt M + M/Real.sqrt a

variable {M N d x y z w a : ℝ}

theorem Coupled.inv (h : Coupled M d x y) (ha : 0 < a)
    (hx : a ≤ x) (hy : a ≤ y) (hd : 0 ≤ d) :
    Coupled (reciprocalCost M a) d x⁻¹ y⁻¹ := by
  have hm := h.nonneg
  have hx' := ha.trans_le hx
  have hy' := ha.trans_le hy
  have ht : 1/a ≤ reciprocalCost M a := le_add_of_nonneg_right (by positivity)
  refine ⟨?_,?_,?_⟩
  · rw [abs_inv,abs_of_pos hx',← one_div]
    exact (one_div_le_one_div_of_le ha hx).trans ht
  · rw [abs_inv,abs_of_pos hy',← one_div]
    exact (one_div_le_one_div_of_le ha hy).trans ht
  rw [show x⁻¹-y⁻¹ = (y-x)/(x*y) by field_simp,abs_div,abs_of_pos (mul_pos hx' hy'),
    abs_sub_comm y]
  calc
    _ ≤ M*d/(x*y) := div_le_div_of_nonneg_right h.2.2 (mul_pos hx' hy').le
    _ ≤ M*d/a^2 := div_le_div_of_nonneg_left (by positivity) (pow_pos ha 2)
      (by rw [sq]; exact mul_le_mul hx hy ha.le hx'.le)
    _ = M/a^2*d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hd

theorem Coupled.div (h : Coupled M d x y) (g : Coupled N d z w) (ha : 0 < a)
    (hz : a ≤ z) (hw : a ≤ w) (hd : 0 ≤ d) :
    Coupled (2*M*reciprocalCost N a) d (x/z) (y/w) := by
  simpa only [div_eq_mul_inv] using h.mul (g.inv ha hz hw hd)

theorem Coupled.sqrt (h : Coupled M d x y) (ha : 0 < a)
    (hx : a ≤ x) (hy : a ≤ y) (hd : 0 ≤ d) :
    Coupled (sqrtCost M a) d (Real.sqrt x) (Real.sqrt y) := by
  have hm := h.nonneg
  have hx' := ha.trans_le hx
  have hy' := ha.trans_le hy
  have ht : Real.sqrt M ≤ sqrtCost M a := le_add_of_nonneg_right (by positivity)
  have hh : Real.sqrt a ≤ Real.sqrt x + Real.sqrt y :=
    (Real.sqrt_le_sqrt hx).trans (le_add_of_nonneg_right (by positivity))
  have hf := (Real.sqrt_pos.mpr ha).trans_le hh
  refine ⟨?_,?_,?_⟩
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_sqrt ((le_abs_self _).trans h.1)).trans ht
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_sqrt ((le_abs_self _).trans h.2.1)).trans ht
  have he : Real.sqrt x - Real.sqrt y = (x-y)/(Real.sqrt x + Real.sqrt y) := by
    rw [eq_div_iff hf.ne']
    nlinarith only [Real.sq_sqrt hx'.le,Real.sq_sqrt hy'.le]
  rw [he,abs_div,abs_of_pos hf]
  calc
    _ ≤ M*d/(Real.sqrt x + Real.sqrt y) := div_le_div_of_nonneg_right h.2.2 hf.le
    _ ≤ M*d/Real.sqrt a := div_le_div_of_nonneg_left (by positivity)
      (Real.sqrt_pos.mpr ha) hh
    _ = M/Real.sqrt a*d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hd

#print axioms Coupled.inv
#print axioms Coupled.div
#print axioms Coupled.sqrt
end Helmholtz.Simple.FiniteMorse.RealArc
end
