import NextB3Physical

/-! Produce a fan from the affine geodesic ODE. Multiplying its
velocity by the metric turns the acceleration equation into the
optical momentum equation used by the transport calculation. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect.Cone
open Helmholtz.Data (Plane Medium)
open Helmholtz.Paper.WKB
open Helmholtz.Concentration (direction)
open Helmholtz.Concentration.BTwo (direction_unit grad grad_eval)
open Helmholtz.Interfaces (SimpleDisc)
open Helmholtz.Interfaces.RayForms (scale_orbit rescaleOrbit initialSpeed phase_uniqueness)
open Helmholtz.Convexity (solution components metric_speed accelerationTerm)
open Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Simple.OpticalWKB (radial angular)
open MeasureTheory Filter Set Metric
open scoped Real ContDiff Topology unitInterval
set_option maxHeartbeats 1800000

variable {n : Medium} {y x v : Plane} {X : ChartMap} {R u θ : ℝ}

theorem momentum_algebra (h : n.n x*‖v‖^2 = 1) :
    fderiv ℝ n.n x v • v + n.n x • (-accelerationTerm n x v) =
      (1/(2*n.n x)) • grad n.n x := by
  apply ext_inner_right ℝ
  intro w
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,grad_eval]
  have he := Variation.pairing_algebra n x v w 0
  rw [inner_zero_right] at he
  have hn := n.pos x
  rw [div_mul_eq_mul_div,one_mul,eq_div_iff (by positivity : 2*n.n x ≠ 0)]
  linear_combination n.n x * he + fderiv ℝ n.n x w * h

structure SmoothFan (n : Medium) (y : Plane) (X : ChartMap) : Prop where
  orbit : OrbitLaw n y X
  chart : ∀ s θ, ChartC 4 X s θ

namespace OrbitLaw
variable (h : OrbitLaw n y X)
include h

theorem origin (θ : ℝ) : X 0 θ = y := by
  obtain ⟨Z,hz,he⟩ := h θ
  rw [he,hz.1]

theorem position (hv : ValidPair n R y (X u θ)) :
    velocity n y (X u θ) = u • direction θ := by
  obtain ⟨Z,hz,he⟩ := h θ
  have hh := scale_orbit hz u
  have h₁ : (rescaleOrbit u Z 1).1 = X u θ := by simp [rescaleOrbit,he]
  rw [velocity,hv.eq hh h₁,hh.1]

theorem kinetic (hn : Differentiable ℝ n.n) (hy : 1 ≤ ‖y‖) (u θ : ℝ) :
    n.n (X u θ) * ‖radial X u θ‖^2 = 1 := by
  obtain ⟨Z,hz,he⟩ := h θ
  have hp : radial X u θ = (Z u).2 := by
    rw [radial,show (fun t => X t θ) = fun t => (Z t).1 from funext he]
    exact (components hz u).1.deriv
  rw [hp,he,metric_speed hn hz,n.exterior _ hy,direction_unit,one_pow,one_mul]

theorem momentum (hn : Differentiable ℝ n.n) (hy : 1 ≤ ‖y‖) (u θ : ℝ) :
    EulerAt n.n X u θ := by
  obtain ⟨Z,hz,he⟩ := h θ
  have hp (s : ℝ) : radial X s θ = (Z s).2 := by
    rw [radial,show (fun t => X t θ) = fun t => (Z t).1 from funext he]
    exact (components hz s).1.deriv
  have hv := h.kinetic hn hy u θ
  rw [hp,he] at hv
  obtain ⟨hx,ha⟩ := components hz u
  have hd := ((hn _).hasFDerivAt.comp_hasDerivAt u hx).smul ha
  unfold EulerAt
  simp only [momentumField,hp,he]
  rw [← momentum_algebra hv]
  simpa only [Function.comp_def,add_comm] using! hd

theorem start (hy : 1 ≤ ‖y‖) (θ : ℝ) : momentumField n.n X 0 θ = direction θ := by
  obtain ⟨Z,hz,he⟩ := h θ
  have hp : radial X 0 θ = (Z 0).2 := by
    rw [radial,show (fun t => X t θ) = fun t => (Z t).1 from funext he]
    exact (components hz 0).1.deriv
  rw [momentumField,h.origin,n.exterior _ hy,one_smul,hp,hz.1]

theorem same (hn : ContDiff ℝ 2 n.n) {φ : ℝ} (he : direction θ = direction φ)
    (s : ℝ) : X s θ = X s φ := by
  obtain ⟨Z,hz,hh⟩ := h θ
  obtain ⟨V,hv,hu⟩ := h φ
  have h₀ : Z 0 = V 0 := by rw [hz.1,hv.1,he]
  rw [hh,hu,phase_uniqueness hn hz.2 hv.2 h₀]

theorem repeats (hn : ContDiff ℝ 2 n.n) {φ : ℝ} (he : direction θ = direction φ) :
    Repeats (θ-φ) X := by
  intro s a
  apply h.same hn
  have hc : Real.cos θ = Real.cos φ := congrArg (fun v : Plane => v 0) he
  have hs : Real.sin θ = Real.sin φ := congrArg (fun v : Plane => v 1) he
  have hd : Real.cos (θ-φ) = 1 := by
    rw [Real.cos_sub,hc,hs]
    nlinarith [Real.sin_sq_add_cos_sq φ]
  have hz : Real.sin (θ-φ) = 0 := by rw [Real.sin_sub,hc,hs]; ring
  ext i
  fin_cases i <;> simp [direction,Real.cos_add,Real.sin_add,hd,hz]

end OrbitLaw

theorem SmoothFan.launch (h : SmoothFan n y X) (hn : Differentiable ℝ n.n)
    (hy : 1 ≤ ‖y‖) (T : ℝ) : Fan n.n X y T := by
  intro θ
  refine ⟨⟨?_,?_⟩,h.orbit.origin θ,h.orbit.start hy θ⟩
  · have he : X 0 = fun _ => y := funext h.orbit.origin
    simp [angular,he]
  intro t _
  have hc := h.chart t θ
  refine ⟨⟨?_,hc.at_point.of_le (by norm_num)⟩,hn _,n.pos _,?_,h.orbit.momentum hn hy _ _⟩
  · filter_upwards [hc] with z hz
    exact hz.differentiableAt (by norm_num)
  exact Eventually.of_forall fun z => by
    rw [opticalSpeed,real_inner_self_eq_norm_sq,h.orbit.kinetic hn hy]

#print axioms SmoothFan.launch
#print axioms OrbitLaw.position
#print axioms OrbitLaw.repeats
end Helmholtz.Simple.Upper.Defect.Cone
end
