import CnReversal
import InxUnitGreen

/-!
Lines 493–505. Derive the normalized far coefficient by sending the
observation radius to infinity with k fixed. The kernel estimate is the
one supplied by InxUnitGreen on the open unit disk.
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


def densitySource (n : Medium) (u : Field) (x : Plane) :=
  ((n x:ℂ)-1)*u x

def moment (n : Medium) (k : ℝ) (u : Field) (θ : ℝ) :=
  ∫ y, densitySource n u y*inc k θ y ∂unitDisk

variable {n : Medium} {k α θ : ℝ} {u : Field} {H : Profile}

theorem density_cont (hn : OriginalMedium n) (hu : Continuous u) :
    Continuous (densitySource n u) :=
  ((Complex.continuous_ofReal.comp hn.1.continuous).sub continuous_const).mul hu

theorem moment_scale (n : Medium) (k : ℝ) (u : Field) (θ : ℝ) :
    volumeMoment n k u θ = (k:ℂ)^2*moment n k u θ := by
  simp only [volumeMoment,moment,defect,densitySource,mul_assoc,integral_const_mul]

theorem axis_unit (θ : ℝ) : ‖axis θ‖ = 1 := by
  have hh : ‖axis θ‖^2 = 1 := by
    rw [polar_sq]
    simp [axis,Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (axis θ)]

theorem remote_distance {r : ℝ} (hr : 1 < r) (θ : ℝ) {y : Plane} (hy : y ∈ ballOne) :
    0 < ‖r • axis θ-y‖ := by
  have hc : ‖r • axis θ‖ = r := by
    rw [norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ r),axis_unit,mul_one]
  have hy' := mem_ball.mp hy
  linarith [norm_sub_norm_le (r • axis θ) y]

theorem kernel_conversion (hk : 0 < k) {r : ℝ} (hr : 1 < r)
    (H : Profile) (θ : ℝ) {y : Plane} (hy : y ∈ ballOne) :
    outgoingScale k r * (freeKernel H k (r • axis θ) y * (k:ℂ)^2) = scaledGreen H k r θ y := by
  have hd := remote_distance hr θ hy
  rw [scaledGreen,green,Helmholtz.Optimality.AngularParity.Disk.gap,if_neg hd.ne',
    abs_of_pos (mul_pos hk hd),freeKernel,norm_sub_rev y _,outgoingScale]
  ring

theorem far_reversal (k θ : ℝ) (y : Plane) :
    farGreen k (opposite θ) y = farConstant k*inc k θ y := by
  rw [farGreen,opposite_projection,inc,mul_neg,neg_neg]

theorem scaled_pair (h : Nicholson H) (d : Relations H) (hl : Lippmann H)
    (hk : 0 < k) (hn : OriginalMedium n) (hu : OutgoingSolution n k α u)
    (r θ : ℝ) :
    Integrable (fun y ↦ outgoingScale k r *
      (freeKernel H k (r • axis θ) y * (k:ℂ)^2) * densitySource n u y) unitDisk ∧
    extractTrace k (u-inc k α) r θ =
      ∫ y, outgoingScale k r * (freeKernel H k (r • axis θ) y * (k:ℂ)^2) *
        densitySource n u y ∂unitDisk := by
  let z := r • axis θ
  have he : (fun y ↦ outgoingScale k r*(freeKernel H k z y*(k:ℂ)^2)*densitySource n u y) =
      fun y ↦ outgoingScale k r*(freeKernel H k z y*defect n k u y) := by
    funext y
    simp only [defect,densitySource,mul_assoc]
  change Integrable (fun y ↦ outgoingScale k r*(freeKernel H k z y*(k:ℂ)^2)*
      densitySource n u y) unitDisk ∧ _ = ∫ y, outgoingScale k r*(freeKernel H k z y*(k:ℂ)^2)*
      densitySource n u y ∂unitDisk
  rw [he]
  constructor
  · obtain ⟨M,hm⟩ := cap_unit (defect_continuous hn.1.continuous k hu.1.1.continuous)
    have hi := (kernel_unit h d hk z).bdd_mul
      (defect_continuous hn.1.continuous k hu.1.1.continuous).aestronglyMeasurable hm
    apply Integrable.const_mul
    simpa only [mul_comm] using hi
  · rw [extractTrace,sectionAt,hl _ hn k hk α u hu,free_on_unit H k (defect_unit hn k u),
      integral_const_mul]

#print axioms density_cont
#print axioms moment_scale
#print axioms axis_unit
#print axioms remote_distance
#print axioms kernel_conversion
#print axioms far_reversal
#print axioms scaled_pair

end Helmholtz.Direct.Comparison
end
