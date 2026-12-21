import NextB3Force

/-! Time differentiation of the angular momentum variation.
The compact interval can start at zero because no division by the
angular density occurs. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect.Cone.Deviation
open Helmholtz.Data (Medium Plane)
open Helmholtz.Paper.WKB
open Helmholtz.Simple.OpticalWKB (radial angular)
open Helmholtz.Concentration.BTwo.Ge (NearC)
open Set Metric MeasureTheory Filter
open scoped Topology Real ContDiff
set_option maxHeartbeats 2300000

variable {n : Medium} {y : Plane} {X : ChartMap} {u t θ : ℝ}

def variation (n : Medium) (X : ChartMap) := angular (momentumField n.n X)
def shear (n : Medium) (X : ChartMap) (θ t : ℝ) :=
  Inner.inner ℝ (variation n X t θ) (quarter (radial X t θ))
def rate (n : Medium) (X : ChartMap) (θ t : ℝ) :=
  shear n X θ t + tang n X θ t * jacobian n X θ t

theorem moment_chart (hc : ChartC 4 X t θ) (hn : ContDiff ℝ 2 n.n) :
    SmoothChart (momentumField n.n X) t θ := by
  have h₂ : ChartC 2 (momentumField n.n X) t θ := by
    filter_upwards [hc.lower (d:=2) (by decide),hc.radial.lower (d:=2) (by decide)] with p hp hv
    exact (hn.contDiffAt.comp p hp).smul hv
  refine ⟨?_,h₂.at_point⟩
  filter_upwards [h₂] with z hz
  exact hz.differentiableAt (by norm_num)

theorem variation_formula (h : GeodesicAt n.n X t θ) :
    variation n X t θ =
      fderiv ℝ n.n (X t θ) (angular X t θ) • radial X t θ +
      n.n (X t θ) • angular (radial X) t θ := by
  have hx := (vertical (H:=X) h.1.1.self_of_nhds).differentiableAt.hasDerivAt
  have hv := (vertical (H:=radial X) h.1.radial.1).differentiableAt.hasDerivAt
  have hd := ((h.2.1.hasFDerivAt.comp_hasDerivAt θ hx).smul hv).deriv
  simpa only [variation,angular,momentumField,Function.comp_def,add_comm] using! hd

theorem shear_formula (h : GeodesicAt n.n X t θ) :
    shear n X θ t = n.n (X t θ) *
      Inner.inner ℝ (angular (radial X) t θ) (quarter (radial X t θ)) := by
  have hz : Inner.inner ℝ (radial X t θ) (quarter (radial X t θ)) = 0 := by
    rw [real_inner_comm,transverse_zero]
  rw [shear,variation_formula h,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,hz,mul_zero,zero_add]

theorem axial_formula (h : GeodesicAt n.n X t θ) (hn : Differentiable ℝ n.n)
    (ht : angular X t θ = jacobian n X θ t • quarter (radial X t θ)) :
    Inner.inner ℝ (variation n X t θ) (radial X t θ) = jacobian n X θ t * side n X θ t := by
  have he := speed_derivative h.1 h.2.1 h.2.2.2.1.self_of_nhds h.2.2.2.1
  have hh : fderiv ℝ n.n (X t θ) (angular X t θ) =
      2*n.n (X t θ)*(jacobian n X θ t * side n X θ t) := by
    rw [metric_rate hn,ht,real_inner_smul_right]
    rfl
  rw [hh] at he
  have hm := n.pos (X t θ)
  rw [variation_formula h,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_self_eq_norm_sq,hh,
    real_inner_comm (radial X t θ) (angular (radial X) t θ)]
  apply mul_left_cancel₀ (show (2:ℝ)*n.n (X t θ) ≠ 0 from by positivity)
  linear_combination he + 4*n.n (X t θ)*(jacobian n X θ t*side n X θ t)*h.speed

theorem variation_dynamics (h : SmoothFan n y X) (hy : 1 ≤ ‖y‖)
    (hn : ContDiff ℝ 2 n.n) (t θ : ℝ) :
    HasDerivAt (fun s => variation n X s θ)
      (fderiv ℝ (force n) (X t θ) (angular X t θ)) t := by
  have hc := moment_chart (h.chart t θ) hn
  have he : radial (momentumField n.n X) t = force n ∘ X t := by
    funext x
    rw [radial,(h.orbit.momentum (hn.differentiable (by norm_num)) hy t x).deriv,
      Function.comp_apply,force_value (hn.differentiable (by norm_num))]
  have hd := (horizontal (H:=angular (momentumField n.n X)) hc.angular.1).differentiableAt.hasDerivAt
  have hh := (vertical (H:=X) ((h.chart t θ).at_point.differentiableAt (by norm_num)))
    |>.differentiableAt.hasDerivAt
  have hv : angular (radial (momentumField n.n X)) t θ =
      fderiv ℝ (force n) (X t θ) (angular X t θ) := by
    rw [angular,he]
    exact (((force_smooth hn).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt θ hh).deriv
  rw [← hv,hc.interchange]
  exact hd

theorem first_rate (h : GeodesicAt n.n X t θ) (hn : Differentiable ℝ n.n)
    (ht : angular X t θ = jacobian n X θ t • quarter (radial X t θ)) :
    HasDerivAt (jacobian n X θ) (rate n X θ t) t := by
  have hv : HasDerivAt (fun a => angular X a θ) (angular (radial X) t θ) t := by
    rw [h.1.interchange]
    exact (horizontal (H:=angular X) h.1.angular.1).differentiableAt.hasDerivAt
  have hP : HasDerivAt (fun a => momentumField n.n X a θ) (force n (X t θ)) t := by
    rw [force_value hn]
    exact h.2.2.2.2
  have hd := pair_derivative hv (quarter.hasFDerivAt.comp_hasDerivAt t hP)
  have he : jacobian n X θ = fun a => Inner.inner ℝ (angular X a θ)
      ((quarter ∘ fun p => momentumField n.n X p θ) a) := by
    funext a
    rw [jacobian,angularDensity,Function.comp_apply,momentumField,map_smul,
      real_inner_smul_right]
  rw [he]
  convert hd using 1
  rw [rate,shear_formula h,Function.comp_apply,momentumField,map_smul,
    real_inner_smul_right,ht,real_inner_smul_left,rotate_pair,
    real_inner_comm (force n (X t θ)) (radial X t θ),mul_comm (jacobian n X θ t)]
  rfl

#print axioms axial_formula
#print axioms variation_dynamics
#print axioms first_rate
end Helmholtz.Simple.Upper.Defect.Cone.Deviation
end
