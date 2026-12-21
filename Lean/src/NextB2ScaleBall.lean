import NextB2ScaleJets

/-! Begin the interpolation with an actual ball average in the
real L² contrast space. This costs h⁻¹ in two dimensions. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder.Scales
open Helmholtz.Data Helmholtz.Interfaces
open Helmholtz.P1S4Mean (unitArea unit_pos area area_pos volume_eq)
open MeasureTheory Filter Set Metric
open scoped Topology ContDiff
set_option maxHeartbeats 2600000

variable {a b : Medium} {h M : ℝ}

def price : ℝ := (Real.sqrt unitArea)⁻¹
theorem price_pos : 0 < price := inv_pos.mpr (Real.sqrt_pos.mpr unit_pos)

theorem mean_bound (a b : Medium) (x : Plane) (hh : 0 < h) :
    ‖∫ z in closedBall x h, perturbE a b z‖ ≤ Real.sqrt (area h)*energyError a b := by
  let e : Contrast := indicatorConstLp 2 measurableSet_closedBall
    (isCompact_closedBall x h).measure_lt_top.ne 1
  have hn : ‖e‖ = Real.sqrt (area h) := by
    unfold e
    rw [norm_indicatorConstLp (by norm_num) (by simp),norm_one,
      one_mul,volume_eq x hh,Real.sqrt_eq_rpow]
    simp
  have he : ⇑(a.l2-b.l2) =ᵐ[volume] perturbE a b := by
    filter_upwards [Lp.coeFn_sub a.l2 b.l2,a.l2_ae,b.l2_ae] with y hy hu hv
    rw [hy,Pi.sub_apply,hu,hv,perturbE]
    ring
  have hid : inner ℝ e (a.l2-b.l2) = ∫ z in closedBall x h, perturbE a b z :=
    (L2.inner_indicatorConstLp_one _ _ (a.l2-b.l2)).trans
      (integral_congr_ae (ae_restrict_of_ae he))
  rw [← hid,← hn]
  exact norm_inner_le_norm _ _

theorem value_bound (p : Prior (perturbE a b) M) (hh : 0 < h) (x : Plane) :
    ‖perturbE a b x‖ ≤ jetNorm (perturbE a b) 1*h + price*energyError a b/h := by
  let f := perturbE a b
  let S := closedBall x h
  have hi : IntegrableOn f S :=
    p.smooth.continuous.continuousOn.integrableOn_compact (isCompact_closedBall x h)
  have hj : IntegrableOn (fun _ : Plane => f x) S :=
    continuousOn_const.integrableOn_compact (isCompact_closedBall x h)
  have ht : ‖∫ z in S, f x-f z‖ ≤ jetNorm f 1*h*volume.real S := by
    apply norm_setIntegral_le_of_norm_le_const (isCompact_closedBall x h).measure_lt_top
    intro z hz
    rw [norm_sub_rev]
    apply (p.low z x).trans
    change z ∈ closedBall x h at hz
    rw [mem_closedBall,dist_eq_norm] at hz
    exact mul_le_mul_of_nonneg_left hz (p.pos (by decide))
  have hA : volume.real S = area h := volume_eq x hh
  have he := norm_le_norm_sub_add (∫ _ in S, f x) (∫ z in S, f z)
  rw [integral_sub hj hi] at ht
  have he' := he.trans (add_le_add ht (mean_bound a b x hh))
  rw [setIntegral_const,norm_smul,hA,Real.norm_of_nonneg (area_pos hh).le] at he'
  apply le_of_mul_le_mul_left _ (area_pos hh)
  refine he'.trans_eq ?_
  have hs := Real.sqrt_pos.mpr unit_pos
  have hsq := Real.sq_sqrt unit_pos.le
  rw [area,Real.sqrt_mul (sq_nonneg h),Real.sqrt_sq hh.le,price]
  rw [mul_add,mul_comm (h^2*unitArea) (jetNorm _ _ * h)]
  congr 1
  calc
    _ = h*(Real.sqrt unitArea)^2*((Real.sqrt unitArea)⁻¹*energyError a b) := by field_simp
    _ = _ := by rw [hsq]; field_simp

theorem first_bound (p : Prior (perturbE a b) M) (hh : 0 < h) :
    h*jetNorm (perturbE a b) 0 ≤ h^2*jetNorm (perturbE a b) 1 + price*energyError a b := by
  have hb : jetNorm (perturbE a b) 0 ≤
      jetNorm (perturbE a b) 1*h + price*energyError a b/h := by
    apply jetNorm_le
    intro x
    rw [norm_iteratedFDeriv_zero]
    exact value_bound p hh x
  apply (mul_le_mul_of_nonneg_left hb hh.le).trans_eq
  field_simp <;> ring

end Helmholtz.Simple.Upper.HalfOrder.Scales
end
