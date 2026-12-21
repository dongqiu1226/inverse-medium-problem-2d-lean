import CnShiftedEnergy

/-!
Equation (dataHS). The transpose is bilinear. The kernel against the
arclength input and output has two factors (2π)⁻¹, one per synthesis.
Compute its L² product norm exactly before deriving an inequality.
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


def pairKernel (n m : Medium) (U V : TotalField) (z : ℝ × ℝ) :=
  pair n m (fun x ↦ U x z.1) (fun x ↦ V x z.2)

def arcScale : ℝ := (2*π)^2

def transposeKernel (n m : Medium) (U V : TotalField) (z : ℝ × ℝ) :=
  pairKernel n m U V z / (arcScale:ℂ)

theorem arcScale_pos : 0 < arcScale := by unfold arcScale; positivity

variable {H : Profile} {F : Forward} {n m : Medium} {U V : TotalField} {k : ℝ}

theorem square_scale (Q : ℝ × ℝ → ℂ) (a : ℂ) :
    squareMass (fun z ↦ a*Q z) = ‖a‖*squareMass Q := by
  simp only [squareMass,norm_mul,mul_pow,integral_const_mul]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]

theorem square_cancel {Q P : ℝ × ℝ → ℂ} {a : ℂ} (ha : 0 < ‖a‖)
    (he : ∀ z, a*Q z = P z) (hi : Integrable (fun z ↦ ‖P z‖^2) (ν.prod ν)) :
    Integrable (fun z ↦ ‖Q z‖^2) (ν.prod ν) ∧ squareMass Q = squareMass P / ‖a‖ := by
  have he' : (fun z ↦ a*Q z) = P := funext he
  have hu : (fun z ↦ ‖Q z‖^2) = fun z ↦ (‖a‖^2)⁻¹*‖P z‖^2 := by
    funext z
    rw [← he z,norm_mul,mul_pow,inv_mul_cancel_left₀ (pow_ne_zero _ ha.ne')]
  rw [hu]
  refine ⟨hi.const_mul _,?_⟩
  rw [← he',square_scale,mul_comm,mul_div_cancel_right₀ _ ha.ne']

theorem dataHS (h : Nicholson H) (d : Relations H) (hl : Lippmann H)
    (hasym : OutgoingHankel H) (ho : ExteriorModes H) (hP : CircleParseval)
    (hk : 0 < k) (hn : OriginalMedium n) (hm : OriginalMedium m)
    (hu : Observes F n k U) (hv : Observes F m k V) :
    Integrable (fun z ↦ ‖transposeKernel n m U V z‖^2) (ν.prod ν) ∧
    squareMass (transposeKernel n m U V) =
      (Real.sqrt (8*π)/arcScale) / (k*Real.sqrt k)*error F n m k := by
  have hp := far_constant_pos hk
  have ha := arcScale_pos
  have hi := (measured_square h d ho hP hk le_rfl hn.2.2 hm.2.2 hu hv).1
  obtain ⟨hj,hme⟩ := shifted_square hu hv hi
  have he (z) : (farConstant k*(arcScale:ℂ))*transposeKernel n m U V z =
      shifted F n m k z := by
    have h₀ : (arcScale:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have h₁ : (arcScale:ℂ)*(pairKernel n m U V z/(arcScale:ℂ)) = pairKernel n m U V z :=
      by field_simp
    rw [transposeKernel,mul_assoc,h₁]
    exact (data_identity h d hl hasym hk hn hm hu.2 hv.2 z.1 z.2).symm
  have hn' : ‖farConstant k*(arcScale:ℂ)‖ = ‖farConstant k‖*arcScale := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ha.le]
  have hpos : 0 < ‖farConstant k*(arcScale:ℂ)‖ := by rw [hn']; exact mul_pos hp ha
  obtain ⟨hs,hs'⟩ := square_cancel hpos he hj
  refine ⟨hs,?_⟩
  rw [hs',hn',hme,far_constant_norm hk]
  field_simp <;> ring

#print axioms arcScale_pos
#print axioms square_scale
#print axioms square_cancel
#print axioms dataHS

end Helmholtz.Direct.Comparison
end
