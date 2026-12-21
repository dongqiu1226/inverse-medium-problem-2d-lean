import CnMeasuredIdentity

/-!
The energy of the reversed angular error is exactly the energy of the
measured matrix. Prove equality of the product integrals, including both
integrability statements, before taking square roots.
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

open Helmholtz.Optimality.AngularParity (farConstant)
open Helmholtz.Optimality.AngularParity.Disk
  (normalizedRadial hankelLead scaledGreen farGreen green)
open Helmholtz.Optimality.AngularParity.Disk.Wide (unit_green)


def shifted (F : Forward) (n m : Medium) (k : ℝ) (z : ℝ × ℝ) :=
  F n k (opposite z.1) z.2-F m k (opposite z.1) z.2

def measured (F : Forward) (n m : Medium) (k : ℝ) (z : ℝ × ℝ) :=
  F n k z.1 z.2-F m k z.1 z.2

def squareMass (P : ℝ × ℝ → ℂ) := Real.sqrt (∫ z, ‖P z‖^2 ∂ν.prod ν)

variable {F : Forward} {n m : Medium} {k : ℝ} {U V : TotalField}

theorem shifted_measurable (hu : Observes F n k U) (hv : Observes F m k V) :
    Measurable (shifted F n m k) :=
  (hu.far_measurable.sub hv.far_measurable).comp
    ((opposite_meas.comp measurable_fst).prodMk measurable_snd)

theorem shifted_square (hu : Observes F n k U) (hv : Observes F m k V)
    (hi : Integrable (fun z ↦ ‖measured F n m k z‖^2) (ν.prod ν)) :
    Integrable (fun z ↦ ‖shifted F n m k z‖^2) (ν.prod ν) ∧
      squareMass (shifted F n m k) = error F n m k := by
  letI := finite_arc
  have hc (α : ℝ) : Continuous (fun β ↦ ‖measured F n m k (β,α)‖^2) :=
    ((hu.far_slice α).sub (hv.far_slice α)).norm.pow 2
  have he (α : ℝ) : (∫ β, ‖shifted F n m k (β,α)‖^2 ∂ν) =
      ∫ β, ‖measured F n m k (β,α)‖^2 ∂ν := opposite_integral (hc α)
  have hj := (integrate_columns (D := 1)
    ((shifted_measurable hu hv).norm.pow_const 2) hi (fun _ ↦ sq_nonneg _)
    (fun _ ↦ sq_nonneg _) (fun α ↦ opposite_integrable (hc α))
    (fun α ↦ by rw [one_mul,he])).1
  refine ⟨hj,?_⟩
  change squareMass (shifted F n m k) = squareMass (measured F n m k)
  rw [squareMass,squareMass,integral_prod_symm _ hj,integral_prod_symm _ hi]
  simp_rw [he]

theorem far_constant_norm (hk : 0 < k) :
    ‖farConstant k‖ = k*Real.sqrt k/Real.sqrt (8*π) := by
  have ht : ‖turn (π/4)‖ = 1 := by simp [turn,Complex.norm_exp]
  rw [farConstant,norm_div,norm_mul,ht,one_mul,norm_pow,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg hk.le,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sqrt_mul (by positivity)]
  have hk' := Real.sqrt_pos.mpr hk
  field_simp
  <;> nlinarith [Real.sq_sqrt hk.le]

theorem far_constant_pos (hk : 0 < k) : 0 < ‖farConstant k‖ := by
  rw [far_constant_norm hk]
  positivity

#print axioms shifted_measurable
#print axioms shifted_square
#print axioms far_constant_norm
#print axioms far_constant_pos

end Helmholtz.Direct.Comparison
end
