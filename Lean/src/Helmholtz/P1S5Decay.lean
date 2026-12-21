import Mathlib

/-!
Class C. Lemma 5.9, source/main.tex 3131–3142.
One real moment costs one power of decay. The rational Laplace factor
has modulus at most one and therefore consumes no moment.
-/
noncomputable section
namespace Helmholtz.P1S5Slice
open MeasureTheory Real Filter
set_option maxHeartbeats 1100000

def Decays (d : ℕ) (f : ℝ → ℂ) :=
  Continuous f ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C*((1+|x|)^d)⁻¹

def moment (f : ℝ → ℂ) (x : ℝ) := (x:ℂ)*f x
def factor (s h : ℝ) (x : ℝ) := (1-Complex.I*(s:ℂ)*h*x)⁻¹

variable {d : ℕ} {f : ℝ → ℂ}

theorem simple_kernel (hd : 2 ≤ d) (x : ℝ) :
    ((1+|x|)^d)⁻¹ ≤ (1+x^2)⁻¹ := by
  rw [← one_div,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  exact le_trans (by nlinarith [sq_abs x,abs_nonneg x] : 1+x^2 ≤ (1+|x|)^2)
    (pow_le_pow_right₀ (by linarith [abs_nonneg x]) hd)

theorem Decays.int (hf : Decays d f) (hd : 2 ≤ d) : Integrable f := by
  obtain ⟨hc,C,hC,hb⟩ := hf
  exact (integrable_inv_one_add_sq.const_mul C).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun x => (hb x).trans
      (mul_le_mul_of_nonneg_left (simple_kernel hd x) hC))

theorem Decays.next (hf : Decays (d+1) f) : Decays d (moment f) := by
  obtain ⟨hc,C,hC,hb⟩ := hf
  refine ⟨by unfold moment; fun_prop,C,hC,?_⟩
  intro x
  rw [moment,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul (show |x| ≤ 1+|x| by linarith) (hb x) (by positivity)
    (by positivity)).trans_eq ?_
  rw [pow_succ]
  field_simp

theorem denominator (s h x : ℝ) : 1 ≤ ‖1-Complex.I*(s:ℂ)*h*x‖ := by
  simpa using Complex.abs_re_le_norm (1-Complex.I*(s:ℂ)*h*x)

theorem factor_norm (s h x : ℝ) : ‖factor s h x‖ ≤ 1 := by
  rw [factor,norm_inv]
  exact inv_le_one_of_one_le₀ (denominator _ _ _)

theorem factor_cont (s h : ℝ) : Continuous (factor s h) := by
  unfold factor
  apply Continuous.inv₀ (by fun_prop)
  intro x
  exact norm_pos_iff.mp (zero_lt_one.trans_le (denominator _ _ _))

theorem Decays.factor_mul (hf : Decays d f) (s h : ℝ) :
    Decays d (fun x => factor s h x*f x) := by
  obtain ⟨hc,C,hC,hb⟩ := hf
  refine ⟨(factor_cont _ _).mul hc,C,hC,?_⟩
  intro x
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (factor_norm _ _ _)).trans (hb x)

#print axioms simple_kernel
#print axioms Decays.int
#print axioms Decays.next
#print axioms denominator
#print axioms factor_norm
#print axioms factor_cont
#print axioms Decays.factor_mul
end Helmholtz.P1S5Slice
end
