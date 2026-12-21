import CnHilbertRows
import WaKernel

/-!
Lemma 2.2. Identify the weighted canonical free resolvent on the
actual source and observation disk. Work directly with equivalence classes.
Defining the value of the kernel at the diagonal has no analytic effect.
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

def freeImage (H : Profile) (S k : ℝ) (f : Space) (x : Plane) :=
  ∫ y, freqKernel H k (x,y)*f y ∂volDisk S

theorem canonical_image (hd : DiskUnique) (h : FreeGreen H)
    (hG : Canonical G 1 k S) (hk : 0 < k) (hS : 3/2 < S) (f : Space) :
    (fun x ↦ ((k:ℂ)^2 • G f : Space) x) =ᵐ[volume]
      (ball S).indicator (freeImage H S k f) := by
  filter_upwards [Lp.coeFn_smul ((k:ℂ)^2) (G f),
    free_representation hd h hG hk hS f] with x hx hy
  rw [hx,Pi.smul_apply,smul_eq_mul,hy]
  by_cases he : x ∈ ball S
  · rw [indicator_of_mem he,indicator_of_mem he,freeImage,volDisk,
      ← integral_indicator (show MeasurableSet (ball S) from measurableSet_ball),freeField,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ ball S <;> simp [freqKernel,ballSource,hy,mul_assoc]
  · simp [he]

theorem freeImage_distance (h : Nicholson H) (d : Relations H)
    (hk : 0 < k) (hs : 0 < s) (hS : 0 < S) (f : Space) (x : Plane) :
    ‖freeImage H S s f x-freeImage H S k f x‖^2 ≤
      (∫ y, squareDiff H k s (x,y) ∂volDisk S) * ‖f‖^2 := by
  have hm (t : ℝ) (ht : 0 < t) : Measurable (fun y ↦ freqKernel H t (x,y)) :=
    (freqKernel_meas d ht).comp (measurable_const.prodMk measurable_id)
  have ha := (disk_apply (hm _ hs) (row_square h d hS hs x) f).1
  have hb := (disk_apply (hm _ hk) (row_square h d hS hk x) f).1
  have hh := (disk_apply ((hm _ hs).sub (hm _ hk))
    (row_difference h d hS hk hs x) f).2
  rw [freeImage,freeImage,← integral_sub ha hb]
  simp only [Pi.sub_apply, sub_mul] at hh
  exact hh

theorem freeImage_square (h : Nicholson H) (d : Relations H)
    (hk : 0 < k) (hs : 0 < s) (hS : 0 < S) (f : Space) :
    (∫ x, ‖freeImage H S s f x-freeImage H S k f x‖^2 ∂volDisk S) ≤
      hilbertDifference H S k s ^ 2 * ‖f‖^2 := by
  have hi := squareDiff_int h d hk hs hS
  have he (p) : ‖squareDiff H k s p‖ = squareDiff H k s p :=
    Real.norm_of_nonneg (sq_nonneg _)
  have hj := ((integrable_prod_iff hi.aestronglyMeasurable).mp hi).2
  simp_rw [he] at hj
  have hn : 0 ≤ ∫ p, squareDiff H k s p ∂(volDisk S).prod (volDisk S) :=
    integral_nonneg (fun _ ↦ sq_nonneg _)
  rw [hilbertDifference,Real.sq_sqrt hn,integral_prod _ hi,← integral_mul_const]
  exact integral_mono_of_nonneg (Eventually.of_forall (fun _ ↦ sq_nonneg _))
    (hj.mul_const _) (Eventually.of_forall (freeImage_distance h d hk hs hS f))

#print axioms canonical_image
#print axioms freeImage_distance
#print axioms freeImage_square

end Helmholtz.WaveWindow.Control
end
