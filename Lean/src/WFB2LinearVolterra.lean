import WFB2Primitive

/-! Invert the linearized integral equation on the whole time interval,
without any smallness assumption on the linearized vector field.
Factorial decay is derived from the ordered integration region. -/
noncomputable section
namespace Helmholtz.WFB2.Paths
open MeasureTheory Set Filter
open scoped unitInterval Topology
set_option maxHeartbeats 1600000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

abbrev PathOp (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  C(I,E) →L[ℝ] C(I,E)

theorem volterra_iterate (A : PathOp E) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ f t, ‖A f t‖ ≤ M * ‖f t‖) (f : C(I,E)) (k : ℕ) (t : I) :
    ‖(((integrate : PathOp E) * A)^k) f t‖ ≤ (M^k / k.factorial * ‖f‖) * (t:ℝ)^k := by
  induction k generalizing t with
  | zero =>
    simpa using f.norm_coe_le_norm t
  | succ k ih =>
    let g := (((integrate : PathOp E) * A)^k) f
    let C := M^k / k.factorial * ‖f‖
    have h (s : ℝ) (hs : s ∈ Icc (0:ℝ) (t:ℝ)) :
        ‖A g (clamp s)‖ ≤ M * C * s^k := by
      rw [mul_assoc]
      apply (hA g _).trans
      apply mul_le_mul_of_nonneg_left _ hM
      rw [clamp_mem (show s ∈ Icc (0:ℝ) 1 from ⟨hs.1,hs.2.trans t.property.2⟩)]
      exact ih _
    rw [pow_succ']
    change ‖integrate (A g) t‖ ≤ _
    rw [integrate_apply]
    refine (intervalIntegral.norm_integral_le_integral_norm t.property.1).trans ?_
    have h₁ : Continuous (fun s => ‖A g (clamp s)‖) :=
      ((A g).continuous.comp clamp_continuous).norm
    have h₂ : Continuous (fun s : ℝ => M * C * s^k) := by fun_prop
    refine (intervalIntegral.integral_mono_on t.property.1 (h₁.intervalIntegrable _ _)
      (h₂.intervalIntegrable _ _) h).trans_eq ?_
    rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (Nat.succ_ne_zero _),
      sub_zero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ M]
    unfold C
    field_simp
    <;> ring

theorem one_sub_unit_of_small_power {R : Type} [NormedRing R] [CompleteSpace R]
    (B : R) {k : ℕ} (hk : ‖B^k‖ < 1) : IsUnit (1 - B) := by
  have h := isUnit_one_sub_of_norm_lt_one hk
  let D := Ring.inverse (1 - B^k)
  let S := ∑ i ∈ Finset.range k, B^i
  have hr : (1-B) * (S * D) = 1 := by
    rw [← mul_assoc,show (1-B) * S = 1-B^k from mul_neg_geom_sum B k]
    exact Ring.mul_inverse_cancel _ h
  have hl : (D * S) * (1-B) = 1 := by
    rw [mul_assoc,show S * (1-B) = 1-B^k from geom_sum_mul_neg B k]
    exact Ring.inverse_mul_cancel _ h
  have he : D * S = S * D := by
    calc
      D * S = (D * S) * ((1-B) * (S * D)) := by rw [hr,mul_one]
      _ = S * D := by rw [← mul_assoc,hl,one_mul]
  rw [he] at hl
  exact ⟨⟨1-B,S*D,hr,hl⟩,rfl⟩

theorem volterra_unit (A : PathOp E) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ f t, ‖A f t‖ ≤ M * ‖f t‖) : IsUnit (1 - (integrate : PathOp E) * A) := by
  obtain ⟨k,hk⟩ := (Real.summable_pow_div_factorial M).tendsto_atTop_zero.eventually
    (gt_mem_nhds zero_lt_one) |>.exists
  refine one_sub_unit_of_small_power (R:=PathOp E) (k:=k) ((integrate : PathOp E) * A) ?_
  have hn : 0 ≤ M^k / k.factorial := by positivity
  refine lt_of_le_of_lt ?_ hk
  apply ContinuousLinearMap.opNorm_le_bound _ hn
  intro f
  apply (((((integrate : PathOp E) * A)^k) f).norm_le (mul_nonneg hn (norm_nonneg _))).mpr
  intro t
  exact (volterra_iterate A hM hA f k t).trans
    (mul_le_of_le_one_right (mul_nonneg hn (norm_nonneg _))
      (pow_le_one₀ t.property.1 t.property.2))

#print axioms volterra_iterate
#print axioms one_sub_unit_of_small_power
#print axioms volterra_unit
end Helmholtz.WFB2.Paths
end
