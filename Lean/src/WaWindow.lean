import WaVariation

/-! Lemma 3.1, lines 597–604. The polynomial time cutoff and its
first derivative vanish at both ends. Its squared mean is exactly 1/630. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate RealInnerProductSpace
namespace Helmholtz.WaveWindow.Control

def bump (T t : ℝ) : ℝ := (t/T)^2*(1+t/T)^2
def slope (T t : ℝ) : ℝ := 2*(t/T)*(1+t/T)*(1+2*(t/T))/T
def curve (T t : ℝ) : ℝ := (2+12*(t/T)+12*(t/T)^2)/T^2

theorem bump_deriv (T t : ℝ) : HasDerivAt (bump T) (slope T t) t := by
  let h := (hasDerivAt_id' t).div_const T
  convert (h.pow 2).mul ((h.const_add 1).pow 2) using 1 <;> try rfl
  unfold slope
  simp only [Pi.pow_apply]
  ring

theorem slope_deriv (T t : ℝ) : HasDerivAt (slope T) (curve T t) t := by
  let h := (hasDerivAt_id' t).div_const T
  convert ((((h.const_mul 2).mul (h.const_add 1)).mul
    ((h.const_mul 2).const_add 1)).div_const T) using 1 <;> try rfl
  unfold curve
  simp only [Pi.mul_apply]
  ring

theorem vanish_left {T : ℝ} (hT : 0 < T) :
    bump T (-T) = 0 ∧ slope T (-T) = 0 := by
  simp [bump,slope,neg_div,div_self hT.ne']

theorem vanish_right (T : ℝ) : bump T 0 = 0 ∧ slope T 0 = 0 := by
  simp [bump,slope]

theorem bump_bounds {T t : ℝ} (ht : 0 < T) (hx : t ∈ Icc (-T) 0) :
    |bump T t| ≤ 1 ∧ |slope T t| ≤ 2/T ∧ |curve T t| ≤ 26/T^2 := by
  have hu : -1 ≤ t/T := (le_div_iff₀ ht).mpr (by linarith [hx.1])
  have hv : t/T ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx.2 ht.le
  have h₁ : |t/T| ≤ 1 := abs_le.mpr ⟨hu,by linarith⟩
  have h₂ : |1+t/T| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h₃ : |1+2*(t/T)| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h₄ : (t/T)^2 ≤ 1 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  refine ⟨?_,?_,?_⟩
  · rw [bump,abs_mul,abs_pow,abs_pow]
    exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) h₁) (by positivity)
      (pow_le_one₀ (abs_nonneg _) h₂)
  · rw [slope,abs_div,abs_of_pos ht,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply div_le_div_of_nonneg_right _ ht.le
    exact (mul_le_of_le_one_right (by positivity) h₃).trans
      ((mul_le_of_le_one_right (by positivity) h₂).trans
        (mul_le_of_le_one_right (by positivity) h₁))
  · rw [curve,abs_div,abs_of_pos (pow_pos ht 2)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (t/T)],by nlinarith⟩

def primitive (T t : ℝ) := T*((t/T)^5/5+2*(t/T)^6/3+6*(t/T)^7/7+(t/T)^8/2+(t/T)^9/9)

theorem primitive_derivative {T : ℝ} (hT : 0 < T) (t : ℝ) :
    HasDerivAt (primitive T) ((bump T t)^2) t := by
  let h := (hasDerivAt_id' t).div_const T
  convert ((((((h.pow 5).div_const 5).add (((h.pow 6).const_mul 2).div_const 3)).add
    (((h.pow 7).const_mul 6).div_const 7)).add ((h.pow 8).div_const 2)).add
      ((h.pow 9).div_const 9)).const_mul T using 1 <;> try rfl
  unfold bump
  ring_nf
  field_simp
  <;> ring

theorem bump_mass {T : ℝ} (hT : 0 < T) :
    ∫ t in -T..0, (bump T t)^2 = T/630 := by
  have hc : Continuous (fun t ↦ (bump T t)^2) := by unfold bump; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ primitive_derivative hT t) (hc.intervalIntegrable _ _)]
  simp only [primitive,neg_div,zero_div,div_self hT.ne']
  ring

#print axioms bump_deriv
#print axioms slope_deriv
#print axioms vanish_left
#print axioms vanish_right
#print axioms bump_bounds
#print axioms primitive_derivative
#print axioms bump_mass
end Helmholtz.WaveWindow.Control
end
