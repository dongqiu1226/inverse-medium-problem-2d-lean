import CnSmoothLog

/-!
Lemma 2.1, Appendix A lines 2702–2704. Pass from force approximation to a true C¹ estimate and supply the nonuniform smooth Lipschitz bound separately.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Moser

open Trace Coarse Evolution Frenet


variable {m n f : Fn} {C R A r : ℝ}

theorem jet_pos (hC : 0 < C) : 0 < logJetCost C := by
  unfold logJetCost valueCost
  positivity

theorem force_reconstruct (hp : ∀ x, 0 < n x) (hq : ∀ x, 0 < m x)
    (x y : Plane) :
    (fderiv ℝ n x - fderiv ℝ m x) y =
      n x * inner ℝ y (force n x-force m x)+(n x-m x)*inner ℝ y (force m x) := by
  have h₁ := hp x
  have h₂ := hq x
  rw [ContinuousLinearMap.sub_apply,inner_sub_right,force_inner,force_inner]
  field_simp
  <;> ring

theorem rebuild_close (hm : Bounds m C) (hμ : Mollified m A r f) (hA : 0 < A)
    (hε : A*Trace.rate r ≤ 1) :
    C1Close (rebuild f) m (logJetCost C*(A*Trace.rate r)) := by
  have hp : ∀ x, 0 < rebuild f x := fun x ↦ Real.exp_pos _
  have hC := hm.cp
  have hr := rate_pos r
  have hJ := jet_pos hC
  have hv : 0 < valueCost C := by unfold valueCost; positivity
  intro x
  obtain ⟨hu,he⟩ := rebuild_value hm hμ hε x
  constructor
  · apply he.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold logJetCost
    linarith [show 0 < Real.exp 2*C by positivity,
      show 0 ≤ valueCost C*C^2 by positivity]
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro y
    rw [Real.norm_eq_abs,force_reconstruct hp hm.pos]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos (hp x)]
    have h₁ : ‖force (rebuild f) x-force m x‖ ≤ A*Trace.rate r := by
      rw [rebuild_force hμ.regular]
      exact hμ.derivative x
    have h₂ := (abs_real_inner_le_norm y _).trans
      (mul_le_mul_of_nonneg_left h₁ (norm_nonneg y))
    have h₃ := (abs_real_inner_le_norm y _).trans
      (mul_le_mul_of_nonneg_left (hm.force_bound x) (norm_nonneg y))
    refine (add_le_add (mul_le_mul hu h₂ (abs_nonneg _) (by positivity))
      (mul_le_mul he h₃ (abs_nonneg _) (by positivity))).trans ?_
    unfold logJetCost
    linarith only [show 0 ≤ valueCost C*(A*Trace.rate r)*‖y‖ by positivity]

theorem exterior_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Plane → E} {a : E} (hf : ∀ p : Plane, R < ‖p‖ → g p = a)
    (x : Plane) (hx : R < ‖x‖) : fderiv ℝ g x = 0 := by
  have he : g =ᶠ[𝓝 x] (fun _ ↦ a) :=
    ((continuous_norm.continuousAt (x := x)).eventually (Ioi_mem_nhds hx)).mono hf
  rw [he.fderiv_eq]
  simp

theorem smooth_coefficient (hs : ContDiff ℝ ∞ n) (hm : Bounds n C)
    (hf : flatOutside n R) : ∃ D : ℝ, Coefficient n D := by
  have h₁ : ContDiff ℝ 1 (fderiv ℝ n) := hs.fderiv_right (by
    have hl (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top
    exact hl 2)
  have h₂ : HasCompactSupport (fderiv ℝ (fderiv ℝ n)) := by
    have hz := exterior_zero (exterior_zero (g := n) (a := 1) (R := R) hf)
    have he : Function.support (fderiv ℝ (fderiv ℝ n)) ⊆ Metric.closedBall (0:Plane) R := by
      intro p hp
      simp only [Metric.mem_closedBall,dist_zero_right]
      exact le_of_not_gt (fun h ↦ hp (hz p h))
    exact (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal he Metric.isClosed_closedBall)
  obtain ⟨M,hM,hb⟩ := global_bound (h₁.continuous_fderiv one_ne_zero) h₂
  refine ⟨max C M,hm.one.trans (le_max_left _ _),hs.differentiable (by simp),hm.pos,
    fun x ↦ (hm.upper x).trans (le_max_left _ _),
    fun x ↦ (hm.inv x).trans (le_max_left _ _),
    fun x ↦ (hm.grad x).trans (le_max_left _ _),?_⟩
  intro x y
  have he := line_change h₁ continuous_const hb y x
  simp only [intervalIntegral.integral_const,sub_zero,one_smul] at he
  exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

#print axioms jet_pos
#print axioms force_reconstruct
#print axioms rebuild_close
#print axioms exterior_zero
#print axioms smooth_coefficient

end Helmholtz.Concentration.Shortening.Rounding.Moser
end
