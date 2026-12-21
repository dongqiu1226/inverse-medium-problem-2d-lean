import NextB3AngularMomentum

/-! Signed angular density satisfies the scalar Jacobi equation.
All identities hold at the source too. In particular the mixed term
in the Euler equation and the derivative of the rotating frame cancel
before we substitute the curvature. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect.Cone
open Helmholtz.Data (Medium Plane)
open Helmholtz.Paper.WKB
open Helmholtz.Simple.OpticalWKB (radial angular)
open Helmholtz.WFB1.Rays (gauss)
open Set Metric MeasureTheory Filter
open scoped Topology Real ContDiff
set_option maxHeartbeats 2300000

variable {n : Medium} {y : Plane} {X : ChartMap} {u t θ : ℝ}

namespace Deviation
def traceOne (n : Medium) (X : ChartMap) (θ t : ℝ) :=
  Inner.inner ℝ (fderiv ℝ (force n) (X t θ) (radial X t θ)) (radial X t θ)
def traceTwo (n : Medium) (X : ChartMap) (θ t : ℝ) :=
  Inner.inner ℝ (fderiv ℝ (force n) (X t θ) (quarter (radial X t θ))) (quarter (radial X t θ))

theorem tang_rate (h : GeodesicAt n.n X t θ) (hn : ContDiff ℝ 2 n.n) :
    HasDerivAt (tang n X θ)
      (traceOne n X θ t - (tang n X θ t)^2 + (side n X θ t)^2) t := by
  have hx := (horizontal (H:=X) h.1.1.self_of_nhds).differentiableAt.hasDerivAt
  have hg := ((force_smooth hn).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hx
  have hd := pair_derivative hg (tangent_dynamics h (hn.differentiable (by norm_num)))
  convert hd using 1 <;> try rfl
  change traceOne n X θ t - (tang n X θ t)^2 + (side n X θ t)^2 =
    traceOne n X θ t + Inner.inner ℝ (force n (X t θ))
      ((-tang n X θ t) • radial X t θ + side n X θ t • quarter (radial X t θ))
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  unfold tang side
  ring

theorem shear_rate (hp : SmoothFan n y X) (hy : 1 ≤ ‖y‖)
    (h : GeodesicAt n.n X t θ) (hn : ContDiff ℝ 2 n.n)
    (ht : angular X t θ = jacobian n X θ t • quarter (radial X t θ)) :
    HasDerivAt (shear n X θ)
      (jacobian n X θ t * traceTwo n X θ t - tang n X θ t * shear n X θ t -
        jacobian n X θ t * (side n X θ t)^2) t := by
  have hv := tangent_dynamics h (hn.differentiable (by norm_num))
  have hd := pair_derivative (variation_dynamics hp hy hn t θ)
    (quarter.hasFDerivAt.comp_hasDerivAt t hv)
  convert hd using 1 <;> try rfl
  rw [Function.comp_apply,ht,map_smul,real_inner_smul_left,map_add,map_smul,map_smul,
    quarter_twice,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    inner_neg_right,axial_formula h (hn.differentiable (by norm_num)) ht]
  unfold traceTwo shear
  ring

theorem second_rate (hp : SmoothFan n y X) (hy : 1 ≤ ‖y‖)
    (h : GeodesicAt n.n X t θ) (hn : ContDiff ℝ 2 n.n)
    (ht : angular X t θ = jacobian n X θ t • quarter (radial X t θ)) :
    HasDerivAt (rate n X θ) (-gauss n (X t θ)*jacobian n X θ t) t := by
  have hd := (shear_rate hp hy h hn ht).add
    ((tang_rate h hn).mul (first_rate h (hn.differentiable (by norm_num)) ht))
  have hc : traceOne n X θ t + traceTwo n X θ t = -gauss n (X t θ) :=
    curvature hn h.speed
  convert hd using 1 <;> try rfl
  rw [← hc,rate]
  ring
end Deviation

open Deviation

theorem SmoothFan.equation (hp : SmoothFan n y X) (hy : 1 ≤ ‖y‖)
    (hn : ContDiff ℝ 2 n.n) (u θ : ℝ) : JacobiEquation n X u θ := by
  have hd := hn.differentiable (by norm_num)
  have hs : GeodesicSegment n.n X u θ := (hp.launch hd hy u θ).1
  refine ⟨rate n X θ,?_⟩
  intro t ht
  have hh := hs.2 t ht
  exact ⟨first_rate hh hd (hs.transverse ht),second_rate hp hy hh hn (hs.transverse ht)⟩

#print axioms SmoothFan.equation
end Helmholtz.Simple.Upper.Defect.Cone
end
