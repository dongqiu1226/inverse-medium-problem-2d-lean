import CnCircleGrowth

/-!
Proposition 3.3, lines 697–704. Replace the two factors in the bilinear
form. Expanding the double error separately avoids choosing arbitrary H²
extensions of a scattered field and keeps the negative norm in all terms.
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


variable {n m : Medium} {u v s t : Field} {A X Y Z W : ℝ}

theorem pair_sub_left (hn : OriginalMedium n) (hm : OriginalMedium m)
    (hu : Continuous u) (hs : Continuous s) (hv : Continuous v) :
    pair n m (u-s) v = pair n m u v - pair n m s v := by
  have hi (f : Field) (h : Continuous f) :=
    spatial_integrable (pair_continuous hn.1.continuous hm.1.continuous h hv)
  rw [pair,pair,pair,← integral_sub (hi _ hu) (hi _ hs)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [pairField,Pi.sub_apply]
  ring

theorem pair_sub_right (hn : OriginalMedium n) (hm : OriginalMedium m)
    (hu : Continuous u) (hv : Continuous v) (ht : Continuous t) :
    pair n m u (v-t) = pair n m u v - pair n m u t := by
  rw [spatial_symmetry,pair_sub_left hn hm hv ht hu,
    spatial_symmetry n m v u,spatial_symmetry n m t u]

theorem replace_identity (hn : OriginalMedium n) (hm : OriginalMedium m)
    (hu : Continuous u) (hv : Continuous v) (hs : Continuous s) (ht : Continuous t) :
    pair n m u v = pair n m s t + pair n m (u-s) v +
      pair n m u (v-t) - pair n m (u-s) (v-t) := by
  rw [pair_sub_left hn hm hu hs hv,pair_sub_right hn hm hu hv ht,
    pair_sub_left hn hm hu hs (hv.sub ht),pair_sub_right hn hm hu hv ht,
    pair_sub_right hn hm hs hv ht]
  abel

theorem replacement (hA : DualConstant A) (hn : OriginalMedium n) (hm : OriginalMedium m)
    (hu : Htwo (17/16) u X) (hv : Htwo (17/16) v Y) (hs : Continuous s)
    (ht : Continuous t) (he : Htwo (17/16) (u-s) Z) (hd : Htwo (17/16) (v-t) W) :
    ‖pair n m u v‖ ≤ ‖pair n m s t‖ + A*(Z*Y+X*W+Z*W)*negative n m := by
  rw [replace_identity hn hm hu.1 hv.1 hs ht]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_add_le _ _) (hA n m hn hm _ _ _ _ he hd)).trans
  apply (add_le_add (add_le_add (norm_add_le _ _) (hA n m hn hm _ _ _ _ hu hd)) le_rfl).trans
  linarith only [hA n m hn hm _ _ _ _ he hv]

#print axioms pair_sub_left
#print axioms pair_sub_right
#print axioms replace_identity
#print axioms replacement

end Helmholtz.Direct.Comparison
end
