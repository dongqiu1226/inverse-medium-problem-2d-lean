import CnCanonicalKernel

/-!
Lemma 2.2. Operator-norm continuity of k²R₁(k) with both cutoffs at S.
The normalization of the inverse Laplacian is fixed by free_representation,
and the same operator acts on every whole-plane L² input.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
open Helmholtz.Direct.Comparison
namespace Helmholtz.WaveWindow.Control

open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae volumeFactor ball_norm)

open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent

open Helmholtz.Optimality.AngularParity.Disk (ballOne ball_meas)
open Helmholtz.Optimality.AngularParity.Disk.Wide (unitDisk unit_ae unit_inverse inverse_product)

open Helmholtz.Concentration (hat)
open Helmholtz.Concentration.Shortening.Rounding.Trace (powerEnergy power_nn Sobolev)


variable {H : Profile} {S k s : ℝ} {G J : Resolvent}

theorem canonical_square (h : Nicholson H) (d : Relations H)
    (hd : DiskUnique) (hG : FreeGreen H)
    (hj : Canonical J 1 s S) (hg : Canonical G 1 k S)
    (hk : 0 < k) (hs : 0 < s) (hS : 3/2 < S) (f : Space) :
    ‖(s:ℂ)^2 • J f - (k:ℂ)^2 • G f‖^2 ≤
      hilbertDifference H S k s ^ 2 * ‖f‖^2 := by
  apply le_trans _ (freeImage_square h d hk hs (by linarith) f)
  rw [Helmholtz.WaveWindow.FirstWave.PlanarTests.space_mass,volDisk,
    ← integral_indicator (show MeasurableSet (ball S) from measurableSet_ball)]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub ((s:ℂ)^2 • J f) ((k:ℂ)^2 • G f),
    canonical_image hd hG hj hs hS f,canonical_image hd hG hg hk hS f] with x hx hy hz
  rw [hx,Pi.sub_apply,hy,hz]
  by_cases he : x ∈ ball S <;> simp [he]

theorem canonical_difference (h : Nicholson H) (d : Relations H)
    (hd : DiskUnique) (hG : FreeGreen H)
    (hj : Canonical J 1 s S) (hg : Canonical G 1 k S)
    (hk : 0 < k) (hs : 0 < s) (hS : 3/2 < S) :
    ‖(s:ℂ)^2 • J - (k:ℂ)^2 • G‖ ≤ hilbertDifference H S k s := by
  have hp : 0 ≤ hilbertDifference H S k s := Real.sqrt_nonneg _
  apply ContinuousLinearMap.opNorm_le_bound _ hp
  intro f
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply]
  apply le_of_sq_le_sq _ (mul_nonneg hp (norm_nonneg _))
  rw [mul_pow]
  exact canonical_square h d hd hG hj hg hk hs hS f

theorem weighted_free_continuous (h : Nicholson H) (d : Relations H)
    (hd : DiskUnique) (hG : FreeGreen H)
    (hS : 3/2 < S) (V : ℝ → Resolvent)
    (hv : ∀ t : ℝ, 0<t → Canonical (V t) 1 t S) (hk : 0 < k) :
    ContinuousAt (fun t : ℝ ↦ (t:ℂ)^2 • V t) k := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hh := hilbertDifference_zero h d hk (show 0 < S by linarith)
  filter_upwards [Ioi_mem_nhds hk,hh.eventually (Iio_mem_nhds he)] with s hs he'
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (canonical_difference h d hd hG (hv s hs) (hv k hk)
    hk hs hS) he'

#print axioms canonical_square
#print axioms canonical_difference
#print axioms weighted_free_continuous

end Helmholtz.WaveWindow.Control
end
