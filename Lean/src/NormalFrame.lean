import CurvatureBarrier

/-!
Appendix A, regular layers. Explicit two-dimensional linear algebra
for the tangential momentum and the normal forcing. This argument does
not use a preferred angular chart on the curves.
-/
noncomputable section
open Set
open Helmholtz.Concentration
namespace Helmholtz.Concentration.Shortening

def wedge (p q : Plane) := p 0*q 1 - p 1*q 0

theorem pair_formula (p q : Plane) : inner ℝ p q = p 0*q 0 + p 1*q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Real.inner_apply]

theorem wedge_square (p q : Plane) :
    wedge p q ^ 2 = ‖p‖^2*‖q‖^2 - (inner ℝ p q)^2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [pair_formula,wedge]
  ring

theorem double_perp {p q : Plane} (hp : 0 < ‖p‖) (hq : 0 < ‖q‖)
    (ho : inner ℝ p q = 0) {y : Plane} (h₁ : inner ℝ p y = 0)
    (h₂ : inner ℝ q y = 0) : y = 0 := by
  have hd : wedge p q ≠ 0 := by
    have h : 0 < wedge p q ^ 2 := by rw [wedge_square,ho,zero_pow (by norm_num : 2 ≠ 0),sub_zero]; positivity
    exact fun he => by simp [he] at h
  rw [pair_formula] at h₁ h₂
  ext i
  change y i = (0:ℝ)
  apply mul_left_cancel₀ hd
  unfold wedge
  fin_cases i
  · change _ * y 0 = _
    linear_combination q 1*h₁ - p 1*h₂
  · change _ * y 1 = _
    linear_combination -q 0*h₁ + p 0*h₂

theorem normal_decomposition {p F : Plane} (hp : 0 < ‖p‖) (hf : 0 < ‖F‖)
    (ho : inner ℝ p F = 0) (y : Plane) :
    y = (inner ℝ p y/‖p‖^2) • p + (inner ℝ F y/‖F‖^2) • F := by
  rw [← sub_eq_zero]
  apply double_perp hp hf ho
  · rw [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,ho,mul_zero,add_zero,div_mul_cancel₀ _ (by positivity),
      sub_self]
  · rw [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,real_inner_comm p F,ho,mul_zero,zero_add,
      div_mul_cancel₀ _ (by positivity),sub_self]

theorem normal_covector {p F : Plane} (hp : 0 < ‖p‖) (hf : 0 < ‖F‖)
    (ho : inner ℝ p F = 0) {L : Plane →L[ℝ] ℝ} (h : L p = 0) (y : Plane) :
    L y = (inner ℝ F y / ‖F‖^2) * L F := by
  conv_lhs => rw [normal_decomposition hp hf ho y]
  rw [map_add,map_smul,map_smul,h,smul_zero,zero_add,smul_eq_mul]

theorem tangent_span {p F : Plane} (hp : 0 < ‖p‖) (hf : 0 < ‖F‖)
    (ho : inner ℝ p F = 0) {L : Plane →L[ℝ] ℝ} (h : L p = 0) (hF : L F ≠ 0)
    {y : Plane} (hy : L y = 0) : ∃ a : ℝ, y = a • p := by
  have he := normal_covector hp hf ho h y
  rw [hy,eq_comm] at he
  have hu := (mul_eq_zero.mp he).resolve_right hF
  exact ⟨inner ℝ p y / ‖p‖^2, by simpa only [hu,zero_smul,add_zero] using normal_decomposition hp hf ho y⟩

/-- If |F|²/(4m) ≥ δ² then the norm of the negative arrival
covector is at most √m/δ. No derivative of κ occurs. -/
theorem arrival_bound {p F : Plane} (hp : 0 < ‖p‖) (ho : inner ℝ p F = 0)
    {L : Plane →L[ℝ] ℝ} {m δ : ℝ} (hm : 0 < m) (hd : 0 < δ) (h : L p = 0)
    (hF : L F = -2*m) (hk : δ^2 ≤ ‖F‖^2/(4*m)) :
    ‖L‖ ≤ Real.sqrt m / δ := by
  have he := (le_div_iff₀ (by positivity : 0 < 4*m)).mp hk
  have hq : 2*δ*Real.sqrt m ≤ ‖F‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow, Real.sq_sqrt hm.le]
    nlinarith
  have hf : 0 < ‖F‖ := lt_of_lt_of_le (by positivity) hq
  have hc : 2*m ≤ (Real.sqrt m / δ)*‖F‖ := by
    calc
      _ = (Real.sqrt m / δ) * (2*δ*Real.sqrt m) := by
        field_simp
        <;> nlinarith [Real.sq_sqrt hm.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left hq (by positivity)
  apply L.opNorm_le_bound (by positivity)
  intro y
  rw [Real.norm_eq_abs, normal_covector hp hf ho h y, hF, abs_mul, abs_div,
    abs_of_nonneg (sq_nonneg ‖F‖), abs_of_neg (by nlinarith : -2*m < 0)]
  calc
    _ ≤ (‖F‖*‖y‖/‖F‖^2)*(Real.sqrt m/δ*‖F‖) := by
      apply mul_le_mul _ (by linarith) (by nlinarith) (by positivity)
      exact div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) (sq_nonneg _)
    _ = _ := by field_simp

#print axioms pair_formula
#print axioms wedge_square
#print axioms double_perp
#print axioms normal_decomposition
#print axioms normal_covector
#print axioms tangent_span
#print axioms arrival_bound

end Helmholtz.Concentration.Shortening
end
