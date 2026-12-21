import CnScaleDisk

/-!
Lemma 2.2. The weighted outgoing kernel varies continuously in the
square-integral norm on every finite product of equal disks. The argument
at the diagonal does not require the continuous extension of H₀ at zero.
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


variable {H : Profile} {k s S : ℝ}

theorem freqKernel_meas (d : Relations H) (hk : 0 < k) :
    Measurable (freqKernel H k) := by
  have hg : Measurable (fun p : Plane × Plane ↦ k*‖p.2-p.1‖) := by fun_prop
  have hh := (zero_measurable d).comp hg
  have he (p : Plane × Plane) : |k*‖p.2-p.1‖| = k*‖p.2-p.1‖ :=
    abs_of_nonneg (mul_nonneg hk.le (norm_nonneg _))
  simp only [Function.comp_def,he] at hh
  exact measurable_const.mul (measurable_const.mul hh)

theorem freqKernel_cont (d : Relations H) (hk : 0 < k) (p : Plane × Plane) :
    ContinuousAt (fun s ↦ freqKernel H s p) k := by
  have hh : ContinuousAt (fun s : ℝ ↦ H 0 (s*‖p.2-p.1‖)) k := by
    rcases (norm_nonneg (p.2-p.1)).eq_or_lt with ht|ht
    · simp only [← ht,mul_zero]
      exact continuousAt_const
    · exact ContinuousAt.comp (f := fun s : ℝ => s*‖p.2-p.1‖) (x := k)
        (d.1 _ (mul_pos hk ht)).continuousAt
        (show ContinuousAt (fun s : ℝ => s*‖p.2-p.1‖) k by fun_prop)
  exact ((Complex.continuous_ofReal.pow 2).continuousAt.mul
    (continuousAt_const.mul hh))

theorem squareDiff_meas (d : Relations H) (hk : 0 < k) (hs : 0 < s) :
    Measurable (squareDiff H k s) :=
  ((freqKernel_meas d hs).sub (freqKernel_meas d hk)).norm.pow_const _

theorem kernel_envelope_disk (hS : 0 < S) (H : Profile) (K : ℝ) :
    Integrable (kernelEnvelope H K) ((volDisk S).prod (volDisk S)) :=
  (integrable_const _).add ((scaled_product hS).const_mul _)

theorem squareDiff_int (h : Nicholson H) (d : Relations H) (hk : 0 < k)
    (hs : 0 < s) (hS : 0 < S) :
    Integrable (squareDiff H k s) ((volDisk S).prod (volDisk S)) := by
  apply ((kernel_envelope_disk hS H (max k s)).const_mul 4).mono'
    (squareDiff_meas d hk hs).aestronglyMeasurable
  filter_upwards with p
  rw [Real.norm_of_nonneg (show 0 ≤ squareDiff H k s p from sq_nonneg _)]
  exact squareDiff_bound h hk hs (le_max_left _ _) (le_max_right _ _) _

def hilbertDifference (H : Profile) (S k s : ℝ) :=
  Real.sqrt (∫ p, squareDiff H k s p ∂(volDisk S).prod (volDisk S))

theorem hilbertDifference_zero (h : Nicholson H) (d : Relations H)
    (hk : 0 < k) (hS : 0 < S) :
    Tendsto (hilbertDifference H S k) (𝓝 k) (𝓝 0) := by
  let μ := (volDisk S).prod (volDisk S)
  have hc (p : Plane × Plane) :
      Tendsto (fun s : ℝ ↦ squareDiff H k s p) (𝓝 k) (𝓝 0) := by
    have h₀ : Tendsto (fun _ : ℝ ↦ freqKernel H k p) (𝓝 k)
        (𝓝 (freqKernel H k p)) := tendsto_const_nhds
    simpa [squareDiff] using (((freqKernel_cont d hk p).tendsto.sub h₀).norm.pow 2)
  have hi : Tendsto (fun s ↦ ∫ p, squareDiff H k s p ∂μ)
      (𝓝 k) (𝓝 (∫ _p, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun p ↦ 4*kernelEnvelope H (k+1) p)
    · filter_upwards [Ioi_mem_nhds hk] with s hs
      exact (squareDiff_meas d hk hs).aestronglyMeasurable
    · filter_upwards [Ioi_mem_nhds hk,Iio_mem_nhds
        (by linarith : k < k+1)] with s hs hs'
      filter_upwards with p
      rw [Real.norm_of_nonneg (show 0 ≤ squareDiff H k s p from sq_nonneg _)]
      exact squareDiff_bound h hk hs (by linarith) (le_of_lt hs') p
    · exact (kernel_envelope_disk hS H (k+1)).const_mul _
    · exact Eventually.of_forall hc
  simpa only [integral_zero,Real.sqrt_zero,hilbertDifference,μ] using! hi.sqrt

#print axioms freqKernel_meas
#print axioms freqKernel_cont
#print axioms squareDiff_meas
#print axioms kernel_envelope_disk
#print axioms squareDiff_int
#print axioms hilbertDifference_zero

end Helmholtz.Direct.Comparison
end
