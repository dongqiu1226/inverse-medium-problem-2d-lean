import CnUnitSupport

/-!
Local integrability at all source points, including the observation point
itself. The chosen value of H₀(0) can be arbitrary. Use the pointwise
Nicholson bound and the two-dimensional inverse-distance integral.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison

open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae volumeFactor ball_norm)

open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent

open Helmholtz.Optimality.AngularParity.Disk (ballOne ball_meas)
open Helmholtz.Optimality.AngularParity.Disk.Wide (unitDisk unit_ae unit_inverse inverse_product)


def dominating (H : Profile) (k r : ℝ) :=
  (1+‖H 0 0‖)+(1/(4*k))*r⁻¹

variable {H : Profile} {n : Medium} {k : ℝ}

theorem kernel_dom (h : Nicholson H) (hk : 0 < k) (x y : Plane) :
    ‖freeKernel H k x y‖ ≤ dominating H k ‖x-y‖ := by
  rw [freeKernel,norm_mul,norm_div,Complex.norm_I,norm_sub_rev y x,dominating]
  have hf : ‖(4:ℂ)‖ = 4 := by norm_num
  rw [hf]
  rcases (norm_nonneg (x-y)).eq_or_lt with hr|hr
  · rw [← hr,mul_zero,inv_zero,mul_zero]
    linarith [norm_nonneg (H 0 0)]
  · have hh := pow_le_pow_left₀ (norm_nonneg _) (zero_decay h (mul_pos hk hr)) 2
    rw [div_pow,Real.sq_sqrt (mul_pos hk hr).le] at hh
    have hd : (1/(4*k))*‖x-y‖⁻¹ = (2:ℝ)^2/(k*‖x-y‖)/16 := by field_simp <;> ring
    rw [hd]
    nlinarith [sq_nonneg (‖H 0 (k*‖x-y‖)‖/4-1/2),norm_nonneg (H 0 0)]

theorem kernel_unit (h : Nicholson H) (d : Relations H) (hk : 0 < k) (x : Plane) :
    Integrable (freeKernel H k x) unitDisk := by
  have hi := (unit_inverse x).1.const_mul (1/(4*k))
  apply ((integrable_const (1+‖H 0 0‖)).add hi).mono'
    (kernel_measurable d hk x).aestronglyMeasurable
  exact Eventually.of_forall (kernel_dom h hk x)

theorem kernel_product (h : Nicholson H) (d : Relations H) (hk : 0 < k) :
    Integrable (fun p : Plane × Plane ↦ freeKernel H k p.1 p.2) (unitDisk.prod unitDisk) := by
  have hi := inverse_product.const_mul (1/(4*k))
  have hm : Measurable (fun p : Plane × Plane ↦ freeKernel H k p.1 p.2) := by
    have hf : Measurable (fun p : Plane × Plane ↦ k*‖p.2-p.1‖) := by fun_prop
    have he (p : Plane × Plane) : |k*‖p.2-p.1‖| = k*‖p.2-p.1‖ :=
      abs_of_nonneg (mul_nonneg hk.le (norm_nonneg _))
    have hh := (show Measurable (fun _ : Plane × Plane ↦ Complex.I/4)
      from measurable_const).mul ((zero_measurable d).comp hf)
    simpa only [Function.comp_def,he,freeKernel] using! hh
  exact ((integrable_const (1+‖H 0 0‖)).add hi).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun p ↦ kernel_dom h hk p.1 p.2)

theorem weighted_kernel (h : Nicholson H) (d : Relations H)
    (hk : 0 < k) (hn : OriginalMedium n) (x : Plane) :
    Integrable (fun y ↦ freeKernel H k x y*((k:ℂ)^2*((n y:ℂ)-1))) := by
  let a : Field := fun y ↦ (k:ℂ)^2*((n y:ℂ)-1)
  have hc : Continuous a :=
    continuous_const.mul ((Complex.continuous_ofReal.comp hn.1.continuous).sub continuous_const)
  have hs : InUnit (fun y ↦ freeKernel H k x y*a y) := by
    intro y hy
    simp [a,hn.edge hy]
  obtain ⟨M,hm⟩ := cap_unit hc
  apply hs.lift
  simpa only [mul_comm] using (kernel_unit h d hk x).bdd_mul hc.aestronglyMeasurable hm

#print axioms kernel_dom
#print axioms kernel_unit
#print axioms kernel_product
#print axioms weighted_kernel

end Helmholtz.Direct.Comparison
end
