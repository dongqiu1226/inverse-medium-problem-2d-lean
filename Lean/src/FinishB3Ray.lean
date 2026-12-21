import FinishB3Primitive

/-! Inverting a ray by its full initial vector. The derivative of the
inverse sends the transverse displacement to t times a unit vector.
This gives a quantitative lower bound for the signed density without
requiring a uniform fifth derivative on the compact closure. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open Helmholtz.Data (Medium Plane)
open Helmholtz.Paper.WKB
open Helmholtz.Concentration (direction)
open Helmholtz.Concentration.BTwo (direction_unit)
open Helmholtz.P1S5Polar (Joint)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.OpticalWKB (angular radial)
open Incoming.Boundary Incoming.Boundary.Flow Defect.Cone
open Set Filter Metric
open scoped Topology ContDiff unitInterval
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

variable {S : Set Medium} {hs : SimpleFamily S} {m : Medium} {X : ChartMap}
  {u θ v r R B c : ℝ} {y : Plane} {p : Source m y r R}

theorem vector_of_orbit (h : OrbitLaw m y X) (hv : ValidPair m R y (X u θ)) :
    velocity m y (X u θ) = u • direction θ := by
  obtain ⟨Z,hz,he⟩ := h θ
  have hh := scale_orbit hz u
  have h₁ : (rescaleOrbit u Z 1).1 = X u θ := by
    simp only [rescaleOrbit,mul_one,he]
  rw [velocity,hv.eq hh h₁,hh.1]

theorem segment_inside (h : OrbitLaw m y p.X) (hd : SimpleDisc m R)
    (hy : 1 ≤ ‖y‖) (hY : ‖y‖ < R) (hu : (u,θ) ∈ p.region) (hv : v ∈ Icc r u) :
    ‖p.X v θ‖ ≤ R := by
  have hp : ValidPair m R y (p.X u θ) := ⟨hd,hY.le,(p.image _ hu).2.le⟩
  have ht := p.small.trans (p.start _ hu).1
  have hq : v/u ∈ I :=
    ⟨div_nonneg (p.small.le.trans hv.1) ht.le,(div_le_one ht).mpr hv.2⟩
  have hz := hp.inside hq
  rwa [(h.matching ht hy hp).2,mul_div_cancel₀ _ ht.ne'] at hz

theorem angular_inverse (h : OrbitLaw m y X) (hd : SimpleDisc m R)
    (hy : ‖y‖ < R) (hz : ‖X u θ‖ < R)
    (hdX : GeodesicAt m.n X u θ)
    (hv : DifferentiableAt ℝ (Function.uncurry (velocity m)) (y,X u θ)) :
    fderiv ℝ (Function.uncurry (velocity m)) (y,X u θ) (0,angular X u θ) =
      u • quarter (direction θ) := by
  have hx : HasDerivAt (X u) (angular X u θ) θ :=
    (vertical (H:=X) hdX.1.1.self_of_nhds).differentiableAt.hasDerivAt
  have he : (fun t => u • direction t) =ᶠ[𝓝 θ] fun t => velocity m y (X u t) := by
    filter_upwards [hx.continuousAt.norm.eventually (Iio_mem_nhds hz)] with t ht
    exact (vector_of_orbit h (u:=u) (θ:=t) ⟨hd,hy.le,le_of_lt ht⟩).symm
  have h₁ := hv.hasFDerivAt.comp_hasDerivAt θ ((hasDerivAt_const θ y).prodMk hx)
  exact (h₁.congr_of_eventuallyEq he).unique ((direction_tangent θ).const_smul u)

theorem angular_lower (h : OrbitLaw m y X) (hd : SimpleDisc m R)
    (hy : ‖y‖ < R) (hz : ‖X u θ‖ < R) (hu : 0 < u)
    (hdX : GeodesicAt m.n X u θ)
    (hv : DifferentiableAt ℝ (Function.uncurry (velocity m)) (y,X u θ))
    (hb : ‖fderiv ℝ (Function.uncurry (velocity m)) (y,X u θ)‖ ≤ B) :
    u ≤ B*‖angular X u θ‖ := by
  let D := fderiv ℝ (Function.uncurry (velocity m)) (y,X u θ)
  have he := (D.le_opNorm (0,angular X u θ)).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  dsimp only [D] at he
  rwa [angular_inverse h hd hy hz hdX hv,norm_smul,Real.norm_of_nonneg hu.le,
    quarter_norm,direction_unit,mul_one,Prod.norm_def,norm_zero,
    max_eq_right (norm_nonneg _)] at he

theorem radial_upper (h : GeodesicAt m.n X u θ)
    (hc : 0 < c) (hl : c ≤ m.n (X u θ)) : ‖radial X u θ‖ ≤ (Real.sqrt c)⁻¹ := by
  have ht := (mul_le_mul_of_nonneg_right hl (sq_nonneg ‖radial X u θ‖)).trans_eq h.speed
  have hq : Real.sqrt c * ‖radial X u θ‖ ≤ 1 := by
    have ha := Real.sqrt_le_sqrt ht
    rwa [Real.sqrt_mul hc.le,Real.sqrt_sq (norm_nonneg _),Real.sqrt_one] at ha
  rw [← one_div,le_div_iff₀ (Real.sqrt_pos.mpr hc),mul_comm]
  exact hq

end Helmholtz.Simple.Upper.Uniform
end
