import HourBVolume

/-! main.tex 1962–1965. Transfer the synthesis norm to the corrected
parametrix using the actual volume remainder and no second operator input. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Columns
open Helmholtz.Paper.Stationary Helmholtz.Data
open MeasureTheory Filter Set
open scoped Real ComplexConjugate
set_option maxHeartbeats 1300000

variable {μ : Space} {ν : Edge} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {P Q : Probe} {f : Plane → ℂ} {A B : ℝ}

def adjointColumn (μ : Space) (P : Probe) (f : Plane → ℂ) (t : ℝ) :=
  ∫ x, conj (P x t)*f x ∂μ

theorem column_int (hp : finite P) (hf : MemLp f 2 μ) (t : ℝ) :
    Integrable (fun x ↦ conj (P x t)*f x) μ := by
  obtain ⟨A,hA⟩ := hp
  have hi := hf.integrable (by norm_num : (1:ENNReal) ≤ 2)
  have hm : Measurable (fun x ↦ P x t) := hA.slice measurable_id measurable_const
  apply (hi.norm.const_mul A).mono'
    ((conj_meas hm).aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards with x
  simp only [Pi.mul_apply,norm_mul,Complex.norm_conj]
  exact mul_le_mul_of_nonneg_right (hA.2 x t) (norm_nonneg _)

theorem adjoint_mem (hp : finite P) (hf : MemLp f 2 μ) :
    MemLp (adjointColumn μ P f) 2 ν := by
  obtain ⟨A,hA⟩ := hp
  have hi := hf.integrable (by norm_num : (1:ENNReal) ≤ 2)
  have hm : Measurable (fun q : ℝ × Plane ↦ P q.2 q.1) :=
    hA.slice measurable_snd measurable_fst
  have hu : Measurable (adjointColumn μ P f) := by
    have he : adjointColumn μ P f = fun t ↦ ∫ x, conj (P x t)*(hf.toLp f) x ∂μ := by
      funext t
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [hx]
    rw [he]
    have hm' := (conj_meas hm).mul ((Lp.stronglyMeasurable (hf.toLp f)).measurable.comp
      measurable_snd)
    exact hm'.stronglyMeasurable.integral_prod_right'.measurable
  apply bounded_L2 (A:=A*(∫ x, ‖f x‖ ∂μ)) hu
  intro t
  rw [← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (column_int ⟨A,hA⟩ hf t).norm (hi.norm.const_mul _)
  intro x
  simp only [Pi.mul_apply,norm_mul,Complex.norm_conj]
  exact mul_le_mul_of_nonneg_right (hA.2 x t) (norm_nonneg _)

theorem op.as_size (ha : 0 ≤ A) (hop : op μ ν P A) (hf : MemLp f 2 μ) :
    size ν (adjointColumn μ P f) ≤ A*size μ f := by
  unfold size
  exact (Real.sqrt_le_sqrt (hop f hf)).trans_eq
    (by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha])

theorem op.grow (ha : 0 ≤ A) (hop : op μ ν P A) (hb : A ≤ B) : op μ ν P B :=
  fun f hf ↦ (hop f hf).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ ha hb _) (integral_nonneg (fun _ ↦ sq_nonneg _)))

theorem op.subtract (hp : finite P) (hq : finite Q) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hP : op μ ν P A) (hQ : op μ ν Q B) : op μ ν (P-Q) (A+B) := by
  intro f hf
  have he : adjointColumn μ (P-Q) f = adjointColumn μ P f - adjointColumn μ Q f := by
    funext t
    rw [Pi.sub_apply,adjointColumn,adjointColumn,adjointColumn,
      ← integral_sub (column_int hp hf t) (column_int hq hf t)]
    simp only [Pi.sub_apply,map_sub,sub_mul]
  have hs : size ν (adjointColumn μ (P-Q) f) ≤ (A+B)*size μ f := by
    rw [he,add_mul]
    exact (size_sub (adjoint_mem hp hf) (adjoint_mem hq hf)).trans
      (add_le_add (op.as_size ha hP hf) (op.as_size hb hQ hf))
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  unfold size at hsq
  rw [mul_pow,Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq
  exact hsq

theorem recover_op {k : ℝ} (hk : 1 ≤ k)
    (hp : finite P) (hq : finite Q) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hP : op μ ν P (A*Real.sqrt (k⁻¹)))
    (hE : hs μ ν (P-Q) ≤ B*k⁻¹*Real.sqrt (k⁻¹)) :
    op μ ν Q ((A+B)*Real.sqrt (k⁻¹)) := by
  have hr := inv_pos.mpr (zero_lt_one.trans_le hk)
  have h₁ := op.subtract hp (hp.diff hq) (by positivity) (hs_nn _ _ _) hP
    (op_of_hs (hp.diff hq))
  rw [sub_sub_cancel] at h₁
  refine op.grow (add_nonneg (by positivity) (hs_nn _ _ _)) h₁ ?_
  rw [add_mul]
  exact add_le_add le_rfl (hE.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hb (inv_le_one_of_one_le₀ hk)) (Real.sqrt_nonneg _)))

#print axioms recover_op
end Helmholtz.Simple.Upper.Columns
end
