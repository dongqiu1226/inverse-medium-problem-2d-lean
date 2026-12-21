import GeWKBGerm
import CoTransportResidual

/-!
Lemma 5.2, lines 1506–1527. Classification C.
Both transport equations are on the Cartesian medium. Only one
derivative of the first correction is used. The conclusions have
the signatures required by the mollified residual estimates.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

variable {X : ChartMap} {j : Polar} {s θ n r : ℝ}
  {φ a b : ScalarField} {Y : Velocity}

theorem velocity_transport (h : PolarAt X j s θ)
    (hy : Y (X s θ) = n • radial X s θ)
    (ha : DifferentiableAt ℝ a (X s θ)) :
    WKB.transport Y a (X s θ) = n*radial (polarValue X a) s θ := by
  have hr : radial (polarValue X a) s θ = fderiv ℝ a (X s θ) (radial X s θ) :=
    along_curve ha h.unit.self_of_nhds
  rw [WKB.transport,hy,map_smul,smul_eq_mul,hr]

theorem polar_transfer (h : PolarAt X j s θ) (hj : 0 < j s θ)
    (hs : n*‖radial X s θ‖^2 = 1) (hy : Y (X s θ) = n • radial X s θ)
    (hφ : SmoothField φ (X s θ)) (hp : Coincide (polarValue X φ) flat s θ)
    (ha : DifferentiableAt ℝ a (X s θ)) :
    transfer Y (laplace φ (X s θ)) a (X s θ) =
      n * OpticalWKB.transport j (polarValue X a) s θ := by
  rw [transfer,phase_laplace h hj hs hφ hp,velocity_transport h hy ha,
    OpticalWKB.transport]
  unfold polarValue
  ring

theorem wkb_transfer (h : PolarAt X j s θ) (hj : 0 < j s θ)
    (hs : n*‖radial X s θ‖^2 = 1) (hy : Y (X s θ) = n • radial X s θ)
    (hφ : SmoothField φ (X s θ)) (hp : Coincide (polarValue X φ) flat s θ)
    (ha : SmoothField a (X s θ)) (hb : DifferentiableAt ℝ b (X s θ))
    (h₀ : Coincide (polarValue X a) (principal j) s θ)
    (h₁ : Coincide (polarValue X b) (secondary j r) s θ)
    (hf : InitialForcing j r s θ) :
    transfer Y (laplace φ (X s θ)) a (X s θ) = 0 ∧
    transfer Y (laplace φ (X s θ)) b (X s θ) = -laplace a (X s θ) := by
  have hd := (horizontal (H := j) h.2.1).differentiableAt
  obtain ⟨ht,ht'⟩ := normalized_transport hj hd hf
  rw [polar_transfer h hj hs hy hφ hp ha.1.self_of_nhds,
    polar_transfer h hj hs hy hφ hp hb,h₀.transport_eq,h₁.transport_eq,
    ht,ht',polar_laplace h hj hs ha,h₀.lap_eq,mul_zero,mul_neg]
  exact ⟨rfl,rfl⟩

#print axioms velocity_transport
#print axioms polar_transfer
#print axioms wkb_transfer
end Helmholtz.Paper.WKB
end
