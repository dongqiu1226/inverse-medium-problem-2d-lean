import GeRigidEstimate

/-!
Lemma 5.3, lines 1557–1581. Classification A/C.
Identify the area integral with the actual L² class used by the
following phase estimate. No representative is evaluated pointwise
outside an almost-everywhere assertion.
-/

noncomputable section
namespace Helmholtz.Simple.Rigidity
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real

open Helmholtz.Simple.OpticalComparison Helmholtz.Simple.CircularData
open Helmholtz.Simple.PhaseLift (energy tangent)

theorem circulation_period (b : ℝ) : circulation b = period b := by
  unfold circulation period
  ring

theorem optical_contrast (d a : Medium) (b : ℝ) :
    opticalEnergy b d.n a.n = ‖opticalL2 d b - opticalL2 a b‖^2 := by
  let v := opticalL2 d b - opticalL2 a b
  have he : ‖v‖^2 = ∫ x, ‖v x‖^2 ∂area b := by
    simpa only [real_inner_self_eq_norm_sq] using L2.inner_def (𝕜 := ℝ) v v
  change _ = ‖v‖^2
  rw [he]
  symm
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (opticalL2 d b) (opticalL2 a b),
    (speed_mem d b).coeFn_toLp,(speed_mem a b).coeFn_toLp] with x hx hd ha
  change ‖v x‖^2 = _
  unfold v
  rw [hx,Pi.sub_apply,opticalL2,opticalL2,hd,ha,Real.norm_eq_abs,sq_abs]
  rfl

theorem rigidity_L2 {b : ℝ} {d a : Medium} {U V : Traces} {X Y : Family}
    (hb : 1 < b) (h : RayData b d.n U X) (g : RayData b a.n V Y)
    (hs : SantaloFormula b d.n X) (ht : SantaloFormula b a.n Y) :
    2*π*‖opticalL2 d b - opticalL2 a b‖^2 ≤
      energy (period b) (PhaseLift.tangent (time b d.n-time b a.n)) := by
  rw [← optical_contrast,← circulation_period]
  exact rigidity hb h g hs ht

#print axioms circulation_period
#print axioms optical_contrast
#print axioms rigidity_L2
end Helmholtz.Simple.Rigidity
end
