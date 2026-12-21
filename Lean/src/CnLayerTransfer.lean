import CnRefinement

/-!
Appendix A, lines 2802–2817. Compare tangential Hessians through the actual force error. Exponents are chosen once and the target metric only needs bounds on its first jet.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Moser

open Trace Coarse Evolution Frenet


variable {m n f : Fn} {C D ε G E : ℝ} {S : Set Plane} {p x : Plane}

theorem rough_tangent (hn : Bounds n C) (hf : Layer n f x)
    (hg : ‖fderiv ℝ f x‖ ≤ G) (he : ‖force n x-force m x‖ ≤ ε)
    (hq : G*ε ≤ 1/C) (y : Plane) (hy : fderiv ℝ f x y = 0) :
    (1/C/2)*‖y‖^2 ≤ metricHessian m f x y := by
  have hC := hn.cp
  have hl : fderiv ℝ f x (force n x-force m x) ≤ 1/C := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ f x).le_opNorm _).trans
      ((mul_le_mul hg he (norm_nonneg _) ((norm_nonneg _).trans hg)).trans hq)
  rw [map_sub] at hl
  have hu : 1/C ≤ n x := by
    rw [div_le_iff₀ hC,mul_comm]
    exact (div_le_iff₀ (hn.pos _)).mp (hn.inv _)
  have hi := (mul_le_mul_of_nonneg_right hu (sq_nonneg ‖y‖)).trans (hf.tangent y hy)
  rw [metricHessian,hy,mul_zero,sub_zero] at hi ⊢
  linarith [mul_le_mul_of_nonneg_right hl (sq_nonneg ‖y‖)]

theorem rough_layer (hm : m x ≤ C) (hn : Bounds n C)
    (hf : Layer n f x) (ht : ∀ᶠ y in 𝓝 x, TwiceAt f y)
    (hg : ‖fderiv ℝ f x‖ ≤ G) (he : ‖force n x-force m x‖ ≤ ε)
    (hq : G*ε ≤ 1/C) : Layer m (scaleValue (2*C^2) f) x := by
  have hC := hn.cp
  have ha : 0 < 2*C^2 := by positivity
  have hd := (scale_grad (2*C^2) hf.twice).self_of_nhds
  refine ⟨scale_twice _ hf.twice,?_,?_,?_⟩
  · have hu : fderiv ℝ (fderiv ℝ (scaleValue (2*C^2) f)) =ᶠ[𝓝 x]
        fun y ↦ (2*C^2) • fderiv ℝ (fderiv ℝ f) y :=
      ht.mono (fun _ hy ↦ scale_second _ hy)
    exact (hf.continuous2.const_smul (2*C^2)).congr_of_eventuallyEq hu
  · rw [hd]
    exact smul_ne_zero ha.ne' hf.regular
  · intro y hy
    rw [hd,ContinuousLinearMap.smul_apply,smul_eq_mul] at hy
    have hy' := (mul_eq_zero.mp hy).resolve_left ha.ne'
    rw [scale_metric _ _ hf.twice]
    calc
      _ ≤ C*‖y‖^2 := mul_le_mul_of_nonneg_right hm (sq_nonneg _)
      _ = (2*C^2)*((1/C/2)*‖y‖^2) := by field_simp <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (rough_tangent hn hf hg he hq y hy') ha.le

theorem transfer_chart (hm : ∀ x, m x ≤ C) (hn : Bounds n C)
    (hc : Coefficient n D) (hS : IsOpen S) (h : ShrinkingCharts n f S p E)
    (hg : ∀ x ∈ S, x ≠ p → ‖fderiv ℝ f x‖ ≤ G)
    (he : ∀ x, ‖force n x-force m x‖ ≤ ε) (hq : G*ε ≤ 1/C) :
    ∃ q : Fn, ContinuousAt q p ∧ (∀ x ∈ S, x ≠ p → q p < q x) ∧
      ∀ x ∈ S, x ≠ p → Layer m q x := by
  have hC := hn.cp
  refine ⟨scaleValue (2*C^2) f,continuousAt_const.mul h.endpoint,
    fun x hx hxp ↦ mul_lt_mul_of_pos_left (h.strict x hx hxp) (by positivity),?_⟩
  intro x hx hxp
  have hh : x ∈ ({p} : Set Plane)ᶜ := hxp
  have ht : ∀ᶠ y in 𝓝 x, TwiceAt f y := by
    filter_upwards [hS.mem_nhds hx,isOpen_compl_singleton.mem_nhds hh] with y hy hy'
    exact (h.regular hc hS y hy hy').twice
  exact rough_layer (hm x) hn (h.regular hc hS x hx hxp) ht (hg _ hx hxp) (he x) hq

#print axioms rough_tangent
#print axioms rough_layer
#print axioms transfer_chart

end Helmholtz.Concentration.Shortening.Rounding.Moser
end
