import GeArcTail

/-!
Lemma 5.6, line 1804. Classification B (one classical improper
integral) and C (all quantitative finite-radius errors).
The only borrowed identity here is the elementary Fresnel limit.
No compact support, derivative or uniform error estimates are borrowed.
Candidate references and remaining checks are recorded in GeFourHours.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

def leading (κ : ℝ) : ℂ :=
  (Real.sqrt (2*Real.pi/|κ|) : ℂ) *
    Complex.exp (((κ/|κ| * Real.pi/4 : ℝ) : ℂ)*Complex.I)

def FresnelLimit : Prop :=
  ∀ κ : ℝ, κ ≠ 0 → Tendsto (fun b : ℝ ↦ fresnel κ (-b) b) atTop (𝓝 (leading κ))

def cost (a : ℝ) := 18/a^3 + 2/a

variable {a κ : ℝ}

theorem cost_nonneg (ha : 0 < a) : 0 ≤ cost a := by
  unfold cost
  positivity

theorem rim_zero (κ : ℝ) : Tendsto (rim κ) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact (tendsto_const_nhds.div_atTop tendsto_id :
    Tendsto (fun x : ℝ ↦ 1/x) atTop (𝓝 (0:ℝ))).congr' <|
    (eventually_gt_atTop (0:ℝ)).mono (fun _ hx ↦ (rim_norm hx κ).symm)

theorem leading_norm (κ : ℝ) : ‖leading κ‖ = Real.sqrt (2*Real.pi/|κ|) := by
  rw [leading,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]

theorem fresnel_adjust (hF : FresnelLimit) (ha : 0 < a) (hk : κ ≠ 0) :
    |κ| * ‖rate κ * (fresnel κ (-a) a - leading κ) - 2 * rim κ a‖ ≤ 18/a^3 := by
  have hf : Tendsto (fun _ : ℝ ↦ fresnel κ (-a) a) atTop
      (𝓝 (fresnel κ (-a) a)) := tendsto_const_nhds
  have hr : Tendsto (fun _ : ℝ ↦ rim κ a) atTop (𝓝 (rim κ a)) := tendsto_const_nhds
  have ht := ((((hf.sub (hF κ hk)).const_mul (rate κ)).sub
    ((hr.sub (rim_zero κ)).const_mul (2:ℂ))).norm).const_mul |κ|
  have hl : Tendsto (fun b : ℝ ↦ |κ| * ‖rate κ * (fresnel κ (-a) a -
      fresnel κ (-b) b) - 2 * (rim κ a - rim κ b)‖) atTop
      (𝓝 (|κ| * ‖rate κ * (fresnel κ (-a) a - leading κ) - 2 * rim κ a‖)) := by
    simpa only [sub_zero] using ht
  apply le_of_tendsto hl
  filter_upwards [eventually_ge_atTop a] with b hb
  have he :
      rate κ * (fresnel κ (-a) a - fresnel κ (-b) b) - 2 * (rim κ a - rim κ b) =
      (-2:ℂ) * (rate κ * osc κ a b white - (rim κ b - rim κ a)) := by
    rw [white_increment ha hb]
    ring
  rw [he,norm_mul,norm_neg,show ‖(2:ℂ)‖ = 2 by norm_num]
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (white_outer ha hb κ) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem fresnel_error (hF : FresnelLimit) (ha : 0 < a) (hk : 1 ≤ |κ|) :
    |κ| * ‖rate κ * (fresnel κ (-a) a - leading κ) - 2 * rim κ a‖ ≤ cost a ∧
    ‖rate κ * (fresnel κ (-a) a - leading κ)‖ ≤ cost a := by
  have hk₀ : κ ≠ 0 := abs_pos.mp (zero_lt_one.trans_le hk)
  have hh := fresnel_adjust hF ha hk₀
  refine ⟨hh.trans (le_add_of_nonneg_right (by positivity)),?_⟩
  have hl := (le_mul_of_one_le_left (norm_nonneg _) hk).trans hh
  have h₂ := norm_sub_le (rate κ * (fresnel κ (-a) a - leading κ) - 2 * rim κ a)
    (-(2 * rim κ a))
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg,norm_mul (2:ℂ) (rim κ a),
    show ‖(2:ℂ)‖ = 2 by norm_num,rim_norm ha] at h₂
  exact h₂.trans ((add_le_add hl le_rfl).trans_eq (by unfold cost; ring))

#print axioms cost_nonneg
#print axioms rim_zero
#print axioms leading_norm
#print axioms fresnel_adjust
#print axioms fresnel_error
end Helmholtz.Simple.FiniteMorse.RealArc
end
