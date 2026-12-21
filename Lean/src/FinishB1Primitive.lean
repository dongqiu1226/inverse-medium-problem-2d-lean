import FinishB1Line
import WFB1Endpoint

/-! The right endpoint constraint is enforced by subtracting a
constant velocity. Its value at zero separation is the first moment
of the constant Christoffel force. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
open Set Filter Metric MeasureTheory
open Helmholtz.Data (Plane)
open Helmholtz.Interfaces.RayForms
open Helmholtz.Interfaces.RayForms.OpticalPath (Path liftPhase)
open Helmholtz.WFB1.Rays (Curve constant shift pairMap)
open Helmholtz.WFB2.Paths (integrate integrate_apply clamp_continuous clamp_mem)
open scoped Topology ContDiff unitInterval
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

theorem primitive_projection (g : Path) (h : Curve) (L : PhaseState →L[ℝ] Plane)
    (he : ∀ s, L (g s) = h s) (t : I) : L (integrate g t) = integrate h t := by
  rw [integrate_apply,integrate_apply]
  erw [← L.intervalIntegral_comp_comm
    ((g.continuous.comp clamp_continuous).intervalIntegrable _ _)]
  simp only [Function.comp_apply, he]

theorem pair_primitive (f g : Curve) :
    integrate (pairMap (f,g)) = pairMap (integrate f,integrate g) := by
  ext1 t
  exact Prod.ext (primitive_projection _ f (ContinuousLinearMap.fst ℝ Plane Plane)
      (fun _ => rfl) t)
    (primitive_projection _ g (ContinuousLinearMap.snd ℝ Plane Plane) (fun _ => rfl) t)

theorem pair_sub (f g h k : Curve) :
    pairMap (f,g) - pairMap (h,k) = pairMap (f-h,g-k) :=
  (map_sub pairMap (f,g) (h,k)).symm

theorem pair_constant (x y : Plane) :
    pairMap (constant x,constant y) = liftPhase (x,y) := rfl

theorem double_constant (v : Plane) : integrate (integrate (constant v)) 1 = (1/2:ℝ) • v := by
  have ht (t : I) : integrate (constant v) t = (t:ℝ) • v := by
    rw [integrate_apply]
    change (∫ _s in (0:ℝ)..(t:ℝ), v) = _
    simp
  rw [integrate_apply]
  change (∫ s in (0:ℝ)..1, integrate (constant v) (Helmholtz.WFB2.Paths.clamp s)) = _
  calc
    _ = ∫ s in (0:ℝ)..1, s • v := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      simp only [ht,clamp_mem hs]
    _ = _ := by rw [intervalIntegral.integral_smul_const,integral_id]; norm_num

theorem shift_zero (F : Curve) : shift F 0 = integrate (integrate F) 1 := by
  change integrate (integrate F) 1 - integrate F 0 = _
  rw [integrate_apply F 0]
  simp

theorem shift_eq (F : Curve) : shift F = constant (shift F 0) - integrate F := by
  rw [shift_zero] <;> rfl

theorem affine_force {q : Curve} {θ : Plane} {ρ : ℝ} {F : Curve}
    (h : q = constant θ + ρ • shift F) :
    ρ • q - integrate (-((ρ^2) • F)) = constant (ρ • (θ + ρ • shift F 0)) := by
  rw [shift_eq F] at h
  rw [h,map_neg,map_smul,map_smul,map_add,map_smul]
  module

#print axioms double_constant
#print axioms affine_force
end Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
end
