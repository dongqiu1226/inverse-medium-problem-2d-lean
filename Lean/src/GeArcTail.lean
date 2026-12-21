import GeArcAmplitudes

/-!
Lemma 5.6, line 1804. Classification C.
The finite-radius correction of the Fresnel integral is essential.
This bound is uniform in the outer radius and does not differentiate
the variable amplitude past order two.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

def white : Scalar := fun _ ↦ 1
def dark : Scalar := fun _ ↦ 0
def rim (κ b : ℝ) : ℂ := quad κ b * ((1/b : ℝ) : ℂ)

variable {a b κ : ℝ}

theorem white_reg (a b : ℝ) : Twice white dark dark a b := by
  unfold Twice First white dark
  exact ⟨⟨fun x _ ↦ hasDerivAt_const x _,continuousOn_const⟩,
    fun x _ ↦ hasDerivAt_const x _,continuousOn_const⟩

theorem white_quad (ha : 0 < a) {x : ℝ} (hx : a ≤ x) :
    quadratic white dark dark x (1/a^2) := by
  have hx₀ := ha.trans_le hx
  simp only [quadratic,white,dark,abs_zero,abs_one]
  refine ⟨?_,by positivity,by positivity⟩
  rw [div_mul_eq_mul_div,one_mul]
  exact (one_le_div (by positivity)).mpr (pow_le_pow_left₀ ha.le hx 2)

theorem rim_norm (ha : 0 < a) (κ : ℝ) : ‖rim κ a‖ = 1/a := by
  rw [rim,norm_mul,norm_quad,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity)]

theorem rim_second (ha : 0 < a) (κ : ℝ) :
    ‖quad κ a * (divide (next white dark) a : ℂ)‖ = 1/a^3 := by
  rw [norm_mul,norm_quad,one_mul,Complex.norm_real,Real.norm_eq_abs]
  simp only [divide,next,white,dark,zero_div,zero_sub,abs_div,abs_neg,
    abs_one,abs_pow,abs_of_pos ha]
  field_simp

theorem white_outer (ha : 0 < a) (hab : a ≤ b) (κ : ℝ) :
    |κ| * ‖rate κ * osc κ a b white - (rim κ b - rim κ a)‖ ≤ 9/a^3 := by
  have hf := white_reg a b
  have hb := ha.trans_le hab
  have h₁ := arc_parts ha hab κ hf.1.cont (first_divide ha hf.1)
  have h₂ := arc_parts ha hab κ (next_cont ha hf.1) (twice_divide ha hf)
  have hh := twice_outer_bound ha hab (by positivity : 0 ≤ 1/a^2)
    hf (fun x hx ↦ white_quad ha hx.1) κ
  have he : edge κ a b (divide white) = rim κ b - rim κ a := rfl
  rw [h₁,he,sub_right_comm,sub_self,zero_sub,norm_neg,← norm_rate,← norm_mul,h₂]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) hh).trans ?_)
  rw [rim_second ha,rim_second hb]
  have h₃ := one_div_le_one_div_of_le (pow_pos ha 3) (pow_le_pow_left₀ ha.le hab 3)
  calc
    _ ≤ 1/a^3 + 1/a^3 + 7*(1/a^2)/a := by gcongr
    _ = _ := by field_simp; ring

theorem white_double (ha : 0 ≤ a) (κ : ℝ) :
    fresnel κ (-a) a = 2 * osc κ 0 a white := by
  have h : fresnel κ (-a) a = osc κ (-a) a white := by simp [osc,fresnel,white]
  rw [h,oscillation_split ha (show ContinuousOn white (sym a) from continuousOn_const),two_mul]
  rfl

theorem white_increment (ha : 0 < a) (hab : a ≤ b) (κ : ℝ) :
    fresnel κ (-b) b = fresnel κ (-a) a + 2 * osc κ a b white := by
  rw [white_double ha.le,white_double (ha.le.trans hab),arc_join ha.le hab κ
    (show ContinuousOn white (Icc 0 b) from continuousOn_const),mul_add]

#print axioms white_reg
#print axioms white_quad
#print axioms rim_norm
#print axioms rim_second
#print axioms white_outer
#print axioms white_double
#print axioms white_increment
end Helmholtz.Simple.FiniteMorse.RealArc
end
