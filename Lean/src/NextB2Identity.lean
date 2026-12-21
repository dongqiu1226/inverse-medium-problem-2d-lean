import HourBStationary
import Helmholtz.P1S5PolarFamily

/-! The expansion is needed on both slots in the larger disk for
duality, including test data meeting the annulus outside B₁. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data Metric
open Helmholtz.P1S5Polar (Coeffs radius coords)
open Helmholtz.P1S5Symbol (fourth)

def FullIdentityE (s : Survey) (a : Medium) (g : Coeffs) : Prop :=
  ∀ x ∈ ball (0:Plane) s.D, ∀ y ∈ ball (0:Plane) s.D, x ≠ y →
    s.j a x y = radius (x,y)*g.D (coords (x,y))*g.J (coords (x,y)) ∧
    (fourth a x)⁻¹*(fourth a y)⁻¹ = g.W (coords (x,y))

end Helmholtz.Simple.Upper
end
