import Helmholtz.P1S5Schur

/-!
Class C. Lemma 5.5, source/main.tex 1659–1663.
Adjoints and L¹ estimates for the concrete off-diagonal kernels.
-/
noncomputable section
namespace Helmholtz.P1S5Kernel
open Helmholtz.Data Helmholtz.P1S5Riesz MeasureTheory Filter
set_option maxHeartbeats 1100000
variable {D : Plane → ℝ} {A : Matrix}

def Bound.act (ha : Bound D A) (v : Contrast) : Contrast :=
  (ha.l2 v).1.toLp _

theorem Bound.ae (ha : Bound D A) (v : Contrast) :
    ⇑(ha.act v) =ᵐ[volume] raw A v := (ha.l2 v).1.coeFn_toLp

theorem Bound.small (ha : Bound D A) (v : Contrast) :
    ‖ha.act v‖ ≤ M D * ‖v‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg ha.mass.le (norm_nonneg _))
  rw [real_energy,mul_pow]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (ha.l2 v).2
  filter_upwards [ha.ae v] with x hx
  rw [hx]

theorem Bound.l1 (ha : Bound D A) {v : Contrast} (hv : Integrable (⇑v) volume) :
    Integrable (⇑(ha.act v)) volume := by
  have hi : Integrable (fun p : Plane × Plane => |v p.2| * D (p.1-p.2))
      (volume.prod volume) := hv.abs.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) ha.has
  have hm : Measurable (fun p : Plane × Plane => v p.2) := (Lp.stronglyMeasurable v).measurable.comp measurable_snd
  have hk : Integrable (fun p : Plane × Plane => A p.1 p.2 * v p.2)
      (volume.prod volume) := by
    refine hi.mono' (ha.meas.mul hm).aestronglyMeasurable ?_
    filter_upwards [off_diag] with p hp
    rw [Real.norm_eq_abs,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (ha.size _ _ (sub_ne_zero.mp hp)) (abs_nonneg _)
  exact hk.integral_prod_left.congr (ha.ae v).symm

def mixed (A : Matrix) (u v : Contrast) (p : Plane × Plane) :=
  u p.1 * (A p.1 p.2 * v p.2)

theorem Bound.mixed_int (ha : Bound D A) (u v : Contrast) :
    Integrable (mixed A u v) (volume.prod volume) := by
  have hu : Measurable (fun p : Plane × Plane => u p.1) := (Lp.stronglyMeasurable u).measurable.comp measurable_fst
  have hv : Measurable (fun p : Plane × Plane => v p.2) := (Lp.stronglyMeasurable v).measurable.comp measurable_snd
  refine ((major_int ha.has v).add (major_int ha.has u).swap).mono'
    (hu.mul (ha.meas.mul hv)).aestronglyMeasurable ?_
  filter_upwards [off_diag] with p hp
  change ‖mixed A u v p‖ ≤ (v p.2)^2 * D (p.1-p.2) + (u p.1)^2 * D (p.2-p.1)
  rw [ha.even p.2,← add_mul,Real.norm_eq_abs,mixed,abs_mul,abs_mul,
    mul_comm |A p.1 p.2|,←mul_assoc]
  have h : |u p.1| * |v p.2| ≤ (v p.2)^2 + (u p.1)^2 := by
    nlinarith [sq_nonneg (|u p.1|-|v p.2|),sq_abs (u p.1),sq_abs (v p.2)]
  linarith only [mul_le_mul h (ha.size _ _ (sub_ne_zero.mp hp)) (abs_nonneg _)
    (by positivity)]

theorem Bound.pair (ha : Bound D A) (u v : Contrast) :
    inner ℝ u (ha.act v) = ∫ p, mixed A u v p ∂(volume.prod volume) := by
  rw [L2.inner_def,integral_prod _ (ha.mixed_int u v)]
  apply integral_congr_ae
  filter_upwards [ha.ae v] with x hx
  rw [hx,Real.inner_apply,raw,← integral_const_mul]
  rfl

theorem Bound.pair_swap (ha : Bound D A) (u v : Contrast) :
    inner ℝ u (ha.act v) = inner ℝ v (ha.adjoint.act u) := by
  rw [ha.pair,ha.adjoint.pair]
  refine (integral_congr_ae ?_).trans
    (integral_prod_swap (mixed (Function.swap A) v u))
  filter_upwards with p
  simp only [mixed,Prod.fst_swap,Prod.snd_swap,Function.swap]
  ring

#print axioms Bound.ae
#print axioms Bound.small
#print axioms Bound.l1
#print axioms Bound.mixed_int
#print axioms Bound.pair
#print axioms Bound.pair_swap
end Helmholtz.P1S5Kernel
end
