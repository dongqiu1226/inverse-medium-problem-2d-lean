import NextB3Launch

/-! A regular affine flow over a slightly larger simple disk produces
a complete punctured polar chart. Its angular derivative is nonzero
by differentiation of the inverse launch map. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect.Cone
open Helmholtz.Data (Plane Medium)
open Helmholtz.Paper.WKB
open Helmholtz.Concentration (direction)
open Helmholtz.Concentration.BTwo (direction_unit)
open Helmholtz.Concentration.BTwo.Ge (NearC)
open Helmholtz.Concentration.P1S5Geometry (polar_coordinates asNumber)
open Helmholtz.Interfaces (SimpleDisc)
open Helmholtz.Interfaces.RayForms (scale_orbit rescaleOrbit initialSpeed phase_uniqueness)
open Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Simple.OpticalWKB (angular)
open MeasureTheory Filter Set Metric
open scoped Real ContDiff Topology unitInterval
set_option maxHeartbeats 2000000

variable {n : Medium} {y z : Plane} {X : ChartMap} {R R₀ r u v θ φ T : ℝ}

theorem launch_exists (h : SimpleDisc n R) (hy : ‖y‖ ≤ R) : ∃ X, OrbitLaw n y X := by
  obtain ⟨F,E,hf,_⟩ := h.2.2 y (mem_closedBall_zero_iff.mpr hy)
  exact ⟨fun u θ => (F (direction θ) u).1,fun θ =>
    ⟨F (direction θ),(hf _).1,fun u => rfl⟩⟩

namespace OrbitLaw
variable (h : OrbitLaw n y X)
include h

theorem onto (hy : 1 ≤ ‖y‖) (hv : ValidPair n R y z) :
    ∃ θ, X (distance n y z) θ = z := by
  let θ := (asNumber (velocity n y z)).arg
  have he : distance n y z • direction θ = velocity n y z := by
    rw [distance,initialSpeed,n.exterior _ hy,Real.sqrt_one,one_mul]
    exact polar_coordinates _
  obtain ⟨Z,hZ,heq⟩ := h θ
  have hd := scale_orbit hZ (distance n y z)
  rw [he] at hd
  have hv' := phase_uniqueness hv.simple.2.1 hd.2 hv.sol.2 (hd.1.trans hv.sol.1.symm)
  refine ⟨θ,?_⟩
  have hk := hv.connected.2
  rw [← hv',rescaleOrbit,mul_one] at hk
  rw [heq]
  exact hk

theorem one_to_one (hy : 1 ≤ ‖y‖) (hu : 0 < u) (hv : 0 < v)
    (hp : ValidPair n R y (X u θ)) (he : X u θ = X v φ) :
    u = v ∧ ∃ d, Repeats d X ∧ θ = φ+d := by
  have hq : ValidPair n R y (X v φ) := he ▸ hp
  have ht := (h.matching hu hy hp).1.symm.trans
    ((congrArg (distance n y) he).trans (h.matching hv hy hq).1)
  subst v
  have hh := (h.position hp).symm.trans ((congrArg (velocity n y) he).trans (h.position hq))
  have heq : direction θ = direction φ := by
    have hx := congrArg (fun w : Plane => u⁻¹ • w) hh
    simpa only [smul_smul,inv_mul_cancel₀ hu.ne',one_smul] using hx
  exact ⟨rfl,θ-φ,h.repeats hp.simple.2.1 heq,by ring⟩

theorem stays (hy : 1 ≤ ‖y‖) (hu : 0 < u) (hp : ValidPair n R y (X u θ))
    (hv : v ∈ Icc 0 u) : ‖X v θ‖ ≤ R := by
  have hi := hp.inside (t:=v/u) ⟨div_nonneg hv.1 hu.le,(div_le_one hu).mpr hv.2⟩
  rw [(h.matching hu hy hp).2,mul_div_cancel₀ _ hu.ne'] at hi
  exact hi
end OrbitLaw

namespace SmoothFan
variable (h : SmoothFan n y X)
include h

theorem angular_ne (hs : SmoothDisk n R₀) (hy : ‖y‖ < R₀)
    (hx : ‖X u θ‖ < R₀) (hu : 0 < u) : angular X u θ ≠ 0 := by
  have hc := vertical (H:=X) ((h.chart u θ).at_point.differentiableAt (by norm_num))
  have hv : DifferentiableAt ℝ (velocity n y) (X u θ) :=
    ((hs.launch (y,X u θ) ⟨mem_ball_zero_iff.mpr hy,mem_ball_zero_iff.mpr hx⟩).comp
      (X u θ) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  have h₁ : HasDerivAt (fun v => velocity n y (X u v))
      (fderiv ℝ (velocity n y) (X u θ) (angular X u θ)) θ := by
    rw [angular,hc.deriv]
    exact hv.hasFDerivAt.comp_hasDerivAt θ hc
  have h₂ := (direction_tangent θ).const_smul u
  have he : (fun v => velocity n y (X u v)) =ᶠ[𝓝 θ] fun v => u • direction v := by
    filter_upwards [hc.continuousAt.norm.eventually (gt_mem_nhds hx)] with v hv'
    exact h.orbit.position ⟨hs.simple,hy.le,le_of_lt hv'⟩
  have hh := congrArg norm (h₁.unique (h₂.congr_of_eventuallyEq he))
  intro hz
  rw [hz,map_zero,norm_zero,norm_smul,quarter_norm,direction_unit,mul_one,
    Real.norm_eq_abs,abs_of_pos hu] at hh
  exact hu.ne hh

theorem flat_point (hs : SimpleDisc n R₀) (hu : 0 < u) (hy : 1+u < ‖y‖) (θ : ℝ) :
    X u θ = y+u • direction θ ∧ ‖X u θ-y‖ = u := by
  have hp := h.launch (hs.2.1.differentiable (by norm_num)) (by linarith) (u+1)
  have he := (hp.flat_near n.exterior ⟨hu,by linarith⟩ hy θ).self_of_nhds.1
  change X u θ = y+u • direction θ at he
  refine ⟨he,?_⟩
  rw [he,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hu,direction_unit,mul_one]

theorem cover (hs : SmoothDisk n R₀) (hn : ContDiff ℝ 3 n.n)
    (hr : 0 < r) (hy : 1+2*r < ‖y‖) (hR : 2*‖y‖-1 < R) (h₀ : R < R₀) :
    ∃ p : Source n y r R, p.X = X := by
  have hy₁ : 1 ≤ ‖y‖ := by linarith
  have hyR : ‖y‖ < R := by linarith
  have hy₀ := hyR.trans h₀
  have hd := smaller hs.simple (by linarith : 1 ≤ R) h₀.le
  have hc : ContinuousOn (distance n y) (closedBall (0:Plane) R) := by
    intro z hz
    exact (hs.distance_cont (mem_ball_zero_iff.mpr hy₀) (mem_ball_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp hz).trans_lt h₀))).continuousWithinAt
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Plane) R).exists_bound_of_continuousOn hc
  let T := max B ‖y‖+1
  have hT : ‖y‖-1 < T := by dsimp [T]; linarith [le_max_right B ‖y‖]
  let region := {p : Coordinates | (r < p.1 ∧ p.1 < T) ∧ X p.1 p.2 ∈ field y r R}
  have hX : Continuous (Function.uncurry X) :=
    continuous_iff_continuousAt.mpr fun p => (h.chart p.1 p.2).at_point.continuousAt
  have hopen : IsOpen region :=
    (isOpen_Ioo.preimage continuous_fst).inter ((field_open y r R).preimage hX)
  have good (p : Coordinates) (hp : p ∈ region) : ValidPair n R y (X p.1 p.2) :=
    ⟨hd,hyR.le,hp.2.2.le⟩
  refine ⟨⟨X,T,region,hr,hy,hR,hT,h.launch (hn.differentiable (by norm_num)) hy₁ T,
    hopen,fun p hp => hp.1,fun p hp => hp.2,?_,?_,?_,?_,fun p _ t _ => h.chart t p.2,
    fun _ _ _ _ => NearC.of_contDiff hn _⟩,rfl⟩
  · intro z hz
    have hv : ValidPair n R y z := ⟨hd,hyR.le,hz.2.le⟩
    have he : y ≠ z := by
      intro he
      have hh := hz.1
      rw [he,sub_self,norm_zero] at hh
      linarith
    obtain ⟨θ,hθ⟩ := h.orbit.onto hy₁ hv
    have hd' := hv.positive he
    have hlo : r < distance n y z := by
      by_contra! hh
      have hv' := (h.flat_point hd hd' (by linarith) θ).2
      rw [hθ] at hv'
      linarith [hz.1]
    have hhi := hB z (mem_closedBall_zero_iff.mpr hz.2.le)
    rw [Real.norm_eq_abs,abs_of_pos hd'] at hhi
    exact ⟨(distance n y z,θ),⟨⟨hlo,by dsimp [T]; linarith [le_max_left B ‖y‖]⟩,
      hθ.symm ▸ hz⟩,hθ⟩
  · intro p hp q hq he
    exact h.orbit.one_to_one hy₁ (hr.trans hp.1.1) (hr.trans hq.1.1) (good p hp) he
  · intro u hu hy' θ
    obtain ⟨he,hh⟩ := h.flat_point hd (hr.trans hu) hy' θ
    have hle := norm_add_le y (u • direction θ)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hr.trans hu),direction_unit,mul_one] at hle
    refine ⟨⟨hu,by linarith⟩,?_,?_⟩
    · exact hu.trans_eq hh.symm
    change ‖X u θ‖ < R
    rw [he]
    linarith
  intro p hp t ht
  apply h.angular_ne hs hy₀ _ (hr.trans_le ht.1)
  exact (h.orbit.stays hy₁ (hr.trans hp.1.1) (good p hp)
    ⟨hr.le.trans ht.1,ht.2⟩).trans_lt h₀
end SmoothFan

#print axioms OrbitLaw.onto
#print axioms SmoothFan.angular_ne
#print axioms SmoothFan.cover
end Helmholtz.Simple.Upper.Defect.Cone
end
