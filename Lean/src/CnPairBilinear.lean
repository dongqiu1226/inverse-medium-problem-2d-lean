import CnHilbertKernel

/-!
The same normalized synthesis is used at both arguments of the contrast
form. Prove both interchanges for arbitrary L² densities, without choosing
a representative of either density pointwise outside its arclength class.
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


def contrastWeight (n m : Medium) (v : Field) (x : Plane) :=
  ((n x:ℂ)-(m x:ℂ))*v x

variable {n m : Medium} {U V : TotalField} {u v : Field}

theorem spatial_symmetry (n m : Medium) (u v : Field) :
    pair n m u v = pair n m v u := by
  unfold pair pairField
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem spatial_plane (hn : OriginalMedium n) (hm : OriginalMedium m)
    (u v : Field) : pair n m u v = ∫ x, contrastWeight n m u x * v x := by
  have hh : InUnit (pairField n m u v) := by
    intro x hx
    simp [pairField,hn.edge hx,hm.edge hx]
  exact hh.integral.symm

theorem pair_average (hn : OriginalMedium n) (hm : OriginalMedium m)
    (hu : Continuous u) (hv : Continuous (Function.uncurry V)) (f : CircleL2) :
    pair n m u (synthesisValue V f) =
      averageTurn (fun α ↦ pair n m u (fun x ↦ V x α)) f := by
  have hc : Continuous (contrastWeight n m u) :=
    ((Complex.continuous_ofReal.comp hn.1.continuous).sub
      (Complex.continuous_ofReal.comp hm.1.continuous)).mul hu
  have hs : InUnit (contrastWeight n m u) := by
    intro x hx
    simp [contrastWeight,hn.edge hx,hm.edge hx]
  have hi : Integrable (contrastWeight n m u) volume := hc.integrable_of_hasCompactSupport hs.compact
  simp_rw [spatial_plane hn hm]
  exact multiplier_swap hv zero_le_one hi (fun _ hx ↦ hs _ hx.le) f

theorem two_averages (hn : OriginalMedium n) (hm : OriginalMedium m)
    (hu : Continuous (Function.uncurry U)) (hv : Continuous (Function.uncurry V))
    (g f : CircleL2) :
    pair n m (synthesisValue U g) (synthesisValue V f) =
      averageTurn (fun β ↦ averageTurn (fun α ↦ pairKernel n m U V (β,α)) f) g := by
  rw [spatial_symmetry,pair_average hn hm (synthesis_cont hv f) hu]
  congr 1
  funext β
  have hc : Continuous (fun x ↦ U x β) := hu.comp (continuous_id.prodMk continuous_const)
  rw [spatial_symmetry,pair_average hn hm hc hv]
  rfl

def tensor (g f : CircleL2) (z : ℝ × ℝ) := g z.1*f z.2

theorem pairing_integral (hn : OriginalMedium n) (hm : OriginalMedium m)
    (hu : Continuous (Function.uncurry U)) (hv : Continuous (Function.uncurry V))
    {g f : CircleL2} (hi : Integrable
      (fun z ↦ transposeKernel n m U V z*tensor g f z) (ν.prod ν)) :
    pair n m (synthesisValue U g) (synthesisValue V f) =
      ∫ z, transposeKernel n m U V z*tensor g f z ∂ν.prod ν := by
  letI := finite_arc
  rw [two_averages hn hm hu hv,integral_prod _ hi]
  unfold averageTurn
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards with β
  rw [← integral_div,← integral_mul_const,← integral_div]
  apply integral_congr_ae
  filter_upwards with α
  rw [transposeKernel,tensor,arcScale,Complex.ofReal_pow]
  ring

#print axioms spatial_symmetry
#print axioms spatial_plane
#print axioms pair_average
#print axioms two_averages
#print axioms pairing_integral

end Helmholtz.Direct.Comparison
end
