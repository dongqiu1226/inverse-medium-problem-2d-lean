import CnTensor

/-!
Equations (identity) and (dataHS), applied to a pair of actual fields.
The upper bound for a window starts at an arbitrary positive lower cutoff.
There is no dependence on a particular density, incidence, or pair of media.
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


def dataCost (a : ℝ) := (Real.sqrt (8*π)/arcScale)/(a*Real.sqrt a)

theorem dataCost_pos {a : ℝ} (ha : 0 < a) : 0 < dataCost a := by
  have hh := arcScale_pos
  unfold dataCost
  positivity

theorem dataCost_anti {a k : ℝ} (ha : 0 < a) (hk : a ≤ k) : dataCost k ≤ dataCost a := by
  have h₀ := ha.trans_le hk
  have hs := arcScale_pos
  unfold dataCost
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact mul_le_mul hk (Real.sqrt_le_sqrt hk) (Real.sqrt_nonneg _) h₀.le

variable {H : Profile} {F : Forward} {n m : Medium} {U V : TotalField} {k a : ℝ}

theorem transpose_measurable (h : Nicholson H) (d : Relations H) (hl : Lippmann H)
    (hasym : OutgoingHankel H) (hk : 0 < k) (hn : OriginalMedium n) (hm : OriginalMedium m)
    (hu : Observes F n k U) (hv : Observes F m k V) :
    Measurable (transposeKernel n m U V) := by
  have he : transposeKernel n m U V =
      fun z ↦ (shifted F n m k z/farConstant k)/(arcScale:ℂ) := by
    funext z
    have h₀ : farConstant k ≠ 0 := norm_pos_iff.mp (far_constant_pos hk)
    rw [transposeKernel,shifted,data_identity h d hl hasym hk hn hm hu.2 hv.2]
    unfold pairKernel
    field_simp
  rw [he]
  exact ((shifted_measurable hu hv).div measurable_const).div measurable_const

theorem measured_pairing (h : Nicholson H) (d : Relations H) (hl : Lippmann H)
    (hasym : OutgoingHankel H) (ho : ExteriorModes H) (hP : CircleParseval)
    (ha : 0 < a) (hk : a ≤ k) (hn : OriginalMedium n) (hm : OriginalMedium m)
    (hu : Observes F n k U) (hv : Observes F m k V) (g f : CircleL2) :
    ‖pair n m (synthesisValue U g) (synthesisValue V f)‖ ≤
      dataCost a*error F n m k*(‖g‖*‖f‖) := by
  have h₀ := ha.trans_le hk
  have hm' := transpose_measurable h d hl hasym h₀ hn hm hu hv
  obtain ⟨hi,he⟩ := dataHS h d hl hasym ho hP h₀ hn hm hu hv
  obtain ⟨hj,ht⟩ := tensor_square g f
  obtain ⟨hs,hb⟩ := square_pairing hm'.aestronglyMeasurable
    (tensor_integrable g f).aestronglyMeasurable hi hj
  rw [pairing_integral hn hm hu.1 hv.1 hs]
  rw [he,ht] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (dataCost_anti ha hk) (Real.sqrt_nonneg _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

#print axioms dataCost_pos
#print axioms dataCost_anti
#print axioms transpose_measurable
#print axioms measured_pairing

end Helmholtz.Direct.Comparison
end
