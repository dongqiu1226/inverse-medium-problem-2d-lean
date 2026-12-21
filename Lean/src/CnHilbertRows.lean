import CnKernelConvergence

/-!
Lemma 2.2. The column acts on whole-plane L² inputs. Integrability and
the operator estimate use the cutoff measure on the integration variable.
The squared row bound is summable in the output variable.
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

open Helmholtz.Concentration (hat)
open Helmholtz.Concentration.Shortening.Rounding.Trace (powerEnergy power_nn Sobolev)


variable {S k s : ℝ} {H : Profile}

theorem disk_apply {P : Field} (hm : Measurable P)
    (hi : Integrable (fun y ↦ ‖P y‖^2) (volDisk S)) (f : Space) :
    Integrable (fun y ↦ P y*f y) (volDisk S) ∧
      ‖∫ y, P y*f y ∂volDisk S‖^2 ≤
        (∫ y, ‖P y‖^2 ∂volDisk S)*‖f‖^2 := by
  have hu := ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hi).norm
  have hv : MemLp (fun y ↦ f y) 2 (volDisk S) := (Lp.memLp f).restrict _
  have hf := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  constructor
  · apply (hi.add hf).mono' (hm.aestronglyMeasurable.mul hv.aestronglyMeasurable)
    filter_upwards with y
    rw [Pi.mul_apply,Pi.add_apply,norm_mul]
    nlinarith [sq_nonneg (‖P y‖-‖f y‖),sq_nonneg ‖P y‖,sq_nonneg ‖f y‖]
  · let u := hu.toLp _
    let v := hv.norm.toLp _
    have he : (‖∫ y, P y*f y ∂volDisk S‖) ≤ inner ℝ u v := by
      apply (norm_integral_le_integral_norm _).trans_eq
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hu.coeFn_toLp,hv.norm.coeFn_toLp] with y hy hz
      change ‖P y*f y‖ = inner ℝ (u y) (v y)
      rw [norm_mul,show u y = ‖P y‖ from hy,show v y = ‖f y‖ from hz,
        Real.inner_apply,mul_comm]
    have h₁ : ‖u‖^2 = ∫ y, ‖P y‖^2 ∂volDisk S := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hu.coeFn_toLp] with y hy
      rw [real_inner_self_eq_norm_sq,show u y = ‖P y‖ from hy,
        Real.norm_of_nonneg (norm_nonneg _)]
    have h₂ : ‖v‖^2 = ∫ y, ‖f y‖^2 ∂volDisk S := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hv.norm.coeFn_toLp] with y hy
      rw [real_inner_self_eq_norm_sq,show v y = ‖f y‖ from hy,
        Real.norm_of_nonneg (norm_nonneg _)]
    apply (pow_le_pow_left₀ (norm_nonneg _) (he.trans (real_inner_le_norm _ _)) 2).trans
    rw [mul_pow,h₂,← h₁,Helmholtz.WaveWindow.FirstWave.PlanarTests.space_mass]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_le_integral (Lp.memLp f).norm.integrable_sq
        (Eventually.of_forall (fun _ ↦ sq_nonneg _))) (sq_nonneg _)

theorem row_square (h : Nicholson H) (d : Relations H)
    (hS : 0 < S) (hk : 0 < k) (x : Plane) :
    Integrable (fun y ↦ ‖freqKernel H k (x,y)‖^2) (volDisk S) := by
  have hi : Integrable (fun y ↦ kernelEnvelope H k (x,y)) (volDisk S) :=
    (integrable_const _).add ((scaled_singular hS x).1.const_mul _)
  have hm : Measurable (fun y ↦ freqKernel H k (x,y)) :=
    (freqKernel_meas d hk).comp (measurable_const.prodMk measurable_id)
  apply hi.mono' (hm.norm.pow_const 2).aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact freqKernel_bound h hk le_rfl _

theorem row_difference (h : Nicholson H) (d : Relations H)
    (hS : 0 < S) (hk : 0 < k) (hs : 0 < s) (x : Plane) :
    Integrable (fun y ↦ squareDiff H k s (x,y)) (volDisk S) := by
  let K := max k s
  have hi : Integrable (fun y ↦ kernelEnvelope H K (x,y)) (volDisk S) :=
    (integrable_const _).add ((scaled_singular hS x).1.const_mul _)
  have hm : Measurable (fun y ↦ squareDiff H k s (x,y)) :=
    (squareDiff_meas d hk hs).comp (measurable_const.prodMk measurable_id)
  apply (hi.const_mul 4).mono' hm.aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_of_nonneg (show 0 ≤ squareDiff H k s (x,y) from sq_nonneg _)]
  exact squareDiff_bound h hk hs (le_max_left _ _) (le_max_right _ _) _

#print axioms disk_apply
#print axioms row_square
#print axioms row_difference

end Helmholtz.Direct.Comparison
end
