import Helmholtz.P1S4ModeBound
import Helmholtz.P1S4Mean
import Helmholtz.P1Low

/-! Lemma 4.2, C. A scaled momentum ball costs exactly one
inverse power of h in the L²-to-pointwise estimate. -/
noncomputable section
open Set Metric MeasureTheory FourierTransform Helmholtz.Data Helmholtz.Interfaces
open Helmholtz.P1S4Mean
open scoped Real
namespace Helmholtz.P1S4Rows

theorem cut_mass (f : State) {r : ℝ} (hr : 0 < r) :
    (∫ ξ in closedBall (0:Plane) r, ‖(𝓕 f : State) ξ‖) ≤
      r*Real.sqrt unitArea * ‖f‖ := by
  let g := test 0 r
  let v := (𝓕 f : State)
  have hb := (P1Low.l1_product g v (Lp.memLp g) (Lp.memLp v)).2
  rw [Lp.toLp_coeFn,Lp.toLp_coeFn] at hb
  have he : (∫ ξ in closedBall (0:Plane) r, ‖v ξ‖) = ∫ ξ, ‖g ξ * v ξ‖ := by
    rw [← integral_indicator measurableSet_closedBall]
    apply integral_congr_ae
    filter_upwards [P1S4Mean.value 0 r] with ξ hξ
    by_cases h : ξ ∈ closedBall 0 r <;> simp [g,h,hξ]
  refine he.trans_le (hb.trans_eq ?_)
  rw [show ‖g‖ = Real.sqrt (area r) from norm_test 0 hr,area,
    Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq hr.le]
  exact congrArg (fun z => r * Real.sqrt unitArea * z) (Lp.norm_fourier_eq f)

def series (b : Pair → ℂ) (h : ℝ) (f : State) (x : Plane) :=
  ∫ ξ, value b h x ξ * (𝓕 f : State) ξ

variable {b : Pair → ℂ} {h C R : ℝ}

theorem Budget.integrable (hb : Budget b C R) (hh : 0 < h) (f : State) (x : Plane) :
    Integrable (fun ξ => value b h x ξ * (𝓕 f : State) ξ) := by
  let g := (𝓕 f : State)
  let S := closedBall (0:Plane) (R/h)
  have hi : IntegrableOn (fun ξ => ‖g ξ‖) S :=
    ((Lp.memLp g).norm.locallyIntegrable (by norm_num)).integrableOn_isCompact
      (isCompact_closedBall _ _)
  have hm := ((integrable_indicator_iff measurableSet_closedBall).mpr hi).const_mul C
  have hc : Continuous (value b h x) := by
    have h₁ := hb.smooth.continuous
    unfold value
    exact (P1S4Mode.mode_continuous.comp
      (continuous_const.prodMk continuous_id)).mul (h₁.comp (by fun_prop))
  refine hm.mono' (hc.aestronglyMeasurable.mul (Lp.memLp g).aestronglyMeasurable) ?_
  filter_upwards with ξ
  by_cases hξ : ξ ∈ S
  · rw [indicator_of_mem hξ,norm_mul]
    exact mul_le_mul_of_nonneg_right (hb.bound h x ξ) (norm_nonneg _)
  · rw [hb.vanish hh x ξ hξ,zero_mul,norm_zero,indicator_of_notMem hξ,mul_zero]

theorem Budget.uniform (hb : Budget b C R) (hh : 0 < h) (f : State) (x : Plane) :
    ‖series b h f x‖ ≤ (C*R*Real.sqrt unitArea/h) * ‖f‖ := by
  have hp := hb.pos
  have hq := hb.radius
  rw [series,← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s:=closedBall 0 (R/h)) (f:=fun ξ => value b h x ξ * (𝓕 f : State) ξ) (fun ξ hξ => by rw [hb.vanish hh x ξ hξ,zero_mul])]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi := ((Lp.memLp (𝓕 f : State)).norm.locallyIntegrable (by norm_num))
    |>.integrableOn_isCompact (isCompact_closedBall 0 (R/h))
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (hi.const_mul C) ?_).trans ?_
  · filter_upwards with ξ
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb.bound h x ξ) (norm_nonneg _)
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (cut_mass f (div_pos hq hh)) hp.le).trans_eq (by ring)

#print axioms cut_mass
#print axioms Budget.integrable
#print axioms Budget.uniform
end Helmholtz.P1S4Rows
end
