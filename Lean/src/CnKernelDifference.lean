import CnFrequencyMean

/-!
Positive-frequency parameter dependence for lines 160–165 and 565.
The value at the diagonal is kept finite but arbitrary. Nicholson controls
the square of the complete k²-weighted kernel on bounded frequency sets.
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


abbrev DiskKernel := Plane × Plane → ℂ

def freqKernel (H : Profile) (k : ℝ) (p : Plane × Plane) :=
  (k:ℂ)^2 * freeKernel H k p.1 p.2

def kernelEnvelope (H : Profile) (K : ℝ) (p : Plane × Plane) :=
  K^4 * ‖H 0 0‖^2 + K^3/4 * ‖p.1-p.2‖⁻¹

def squareDiff (H : Profile) (k s : ℝ) (p : Plane × Plane) :=
  ‖freqKernel H s p - freqKernel H k p‖^2

def kernelDistance (H : Profile) (k s : ℝ) :=
  Real.sqrt (∫ p, squareDiff H k s p ∂unitDisk.prod unitDisk)

variable {H : Profile} {k s K : ℝ}

theorem freqKernel_bound (h : Nicholson H) (hk : 0 < k) (hk' : k ≤ K)
    (p : Plane × Plane) : ‖freqKernel H k p‖^2 ≤ kernelEnvelope H K p := by
  have hK := hk.trans_le hk'
  have eq : ‖freqKernel H k p‖^2 = k^4 * (‖H 0 (k*‖p.1-p.2‖)‖^2/16) := by
    rw [freqKernel,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hk.le,
      freeKernel,norm_mul,norm_div,Complex.norm_I,norm_sub_rev p.2 p.1]
    norm_num <;> ring
  rw [eq,kernelEnvelope]
  rcases (norm_nonneg (p.1-p.2)).eq_or_lt with hz|hz
  · rw [← hz,mul_zero,inv_zero,mul_zero,add_zero]
    exact mul_le_mul (pow_le_pow_left₀ hk.le hk' 4)
      (by nlinarith [sq_nonneg ‖H 0 0‖]) (by positivity) (by positivity)
  · have hh := pow_le_pow_left₀ (norm_nonneg _) (zero_decay h (mul_pos hk hz)) 2
    rw [div_pow,Real.sq_sqrt (mul_pos hk hz).le] at hh
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    calc
      _ ≤ k^4*((2^2/(k*‖p.1-p.2‖))/16) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh (by norm_num))
          (by positivity)
      _ = k^3/4*‖p.1-p.2‖⁻¹ := by field_simp <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ hk.le hk' 3) (by norm_num))
        (by positivity)

theorem squareDiff_bound (h : Nicholson H) (hk : 0 < k) (hs : 0 < s)
    (hk' : k ≤ K) (hs' : s ≤ K) (p : Plane × Plane) :
    squareDiff H k s p ≤ 4*kernelEnvelope H K p := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
  nlinarith only [freqKernel_bound h hk hk' p,freqKernel_bound h hs hs' p,
    sq_nonneg (‖freqKernel H s p‖-‖freqKernel H k p‖)]

theorem kernelEnvelope_integrable (H : Profile) (K : ℝ) :
    Integrable (kernelEnvelope H K) (unitDisk.prod unitDisk) :=
  (integrable_const _).add (inverse_product.const_mul _)

theorem kernelEnvelope_row (H : Profile) (K : ℝ) (x : Plane) :
    Integrable (fun y ↦ kernelEnvelope H K (x,y)) unitDisk :=
  (integrable_const _).add ((unit_inverse x).1.const_mul _)

#print axioms freqKernel_bound
#print axioms squareDiff_bound
#print axioms kernelEnvelope_integrable
#print axioms kernelEnvelope_row

end Helmholtz.Direct.Comparison
end
