import CnUnit

/-!
Appendix A. The signed curvature used in the parabolic equation is
computed from the ordinary derivatives of the material curve. Its
initial value follows from the original circle, not a choice of the
additive constant in a local angle.
-/
noncomputable section
open Set Filter
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening.Frenet
namespace Helmholtz.Concentration.Shortening.Rounding.Evolution

variable {m : Fn} {P : ℝ → ℝ} {Y : Family} {I : Set ℝ} {C t u ρ : ℝ}

theorem curvature_eq (hm : Coefficient m C) (g : ShorteningLaw m I Y P)
    (ht : t ∈ I) (u : ℝ) :
    width P t * curvature m P Y t u =
      m (Y t u)/(2*P t)^2 * wedge (tangent Y t u) (deriv (tangent Y t) u) -
      wedge (tangent Y t u) (force m (Y t u))/2 := by
  let p := tangent Y t u
  have hp := g.positive _ ht
  have hx := hm.pos (Y t u)
  have hb : ‖p‖^2 = (2*P t)^2/m (Y t u) := by
    rw [eq_div_iff hx.ne',mul_comm]
    exact g.unit _ ht u
  obtain ⟨b,hv⟩ := g.normal t ht u
  have hd (x f : Plane) :
      wedge p ((1/(2*P t)^2) • (x - ((‖p‖^2/2) • f - (inner ℝ p f) • p)) + b • p) =
        1/(2*P t)^2 * (wedge p x - ‖p‖^2/2*wedge p f) := by
    simp only [wedge,PiLp.smul_apply,PiLp.add_apply,PiLp.sub_apply,smul_eq_mul]
    ring
  rw [curvature_wedge hm,hv,naturalCurvature,Mollify.acceleration,hd,hb,width]
  field_simp
  <;> ring

theorem direction_wedge (hs : ContDiff ℝ ∞ m) (hm : Coefficient m C)
    (h : Classical I Y) (g : ShorteningLaw m I Y P) (ht : t ∈ I) (u : ℝ) :
    wedge (direction m P Y t u) (deriv (direction m P Y t) u) =
      m (Y t u)/(2*P t)^2 * wedge (tangent Y t u) (deriv (tangent Y t) u) := by
  have hn : ContDiffAt ℝ ∞ (normalize m P Y t) u :=
    (normalization_smooth hs hm h g ht u).comp u (contDiffAt_const.prodMk contDiffAt_id)
  have hd := ((hn.differentiableAt (by norm_num)).hasDerivAt.smul (h.twice ht u)).deriv
  change deriv (direction m P Y t) u = _ at hd
  rw [hd,direction,wedge_motion]
  rw [← sq,normalize,div_pow,conformal_sq hm]

theorem angle_velocity {f : Family} {θ : Scalar}
    (hθ : C1At θ t u)
    (he : ∀ᶠ v in 𝓝 u, Real.cos (θ t v) = f t v 0 ∧ Real.sin (θ t v) = f t v 1) :
    wedge (f t u) (deriv (f t) u) = U θ t u := by
  have hd := hθ.second
  have h₀ : f t =ᶠ[𝓝 u] fun v => pair (Real.cos (θ t v)) (Real.sin (θ t v)) := by
    filter_upwards [he] with v hv
    rw [hv.1,hv.2,pair_coordinates]
  have h₁ := (hd.cos.smul_const (basis 0)).add (hd.sin.smul_const (basis 1))
  have h₂ := h₁.congr_of_eventuallyEq h₀
  have h₃ := he.self_of_nhds
  rw [h₂.deriv,wedge,← h₃.1,← h₃.2]
  simp [basis]
  <;> linear_combination U θ t u * Real.sin_sq_add_cos_sq (θ t u)

theorem angle_curvature (hs : ContDiff ℝ ∞ m) (hm : Coefficient m C)
    (h : Classical I Y) (g : ShorteningLaw m I Y P) (ht : t ∈ I)
    {θ : Scalar} (hθ : C1At θ t u)
    (he : ∀ᶠ v in 𝓝 u, Real.cos (θ t v) = direction m P Y t v 0 ∧
      Real.sin (θ t v) = direction m P Y t v 1) :
    U θ t u - wedge (tangent Y t u) (force m (Y t u))/2 =
      width P t*curvature m P Y t u := by
  rw [curvature_eq hm g ht,← direction_wedge hs hm h g ht,angle_velocity hθ he]

theorem circle_second (ρ u : ℝ) :
    deriv (tangent (fun _ => circle ρ) 0) u = (-((2*π)^2)) • circle ρ u := by
  have hu := (hasDerivAt_id' u).const_mul (2*π)
  have hx : HasDerivAt (circleX ρ) (ρ*(-Real.sin (2*π*u)*(2*π))) u := by
    simpa only [circleX,mul_one] using! hu.cos.const_mul ρ
  have hy : HasDerivAt (circleY ρ) (ρ*(Real.cos (2*π*u)*(2*π))) u := by
    simpa only [circleY,mul_one] using! hu.sin.const_mul ρ
  have hd := (((hy.const_mul (-(2*π))).smul_const (basis 0)).add
    ((hx.const_mul (2*π)).smul_const (basis 1))).deriv
  have he : tangent (fun _ => circle ρ) 0 =
      (fun s => pair (-(2*π)*circleY ρ s) (2*π*circleX ρ s)) :=
    funext (circle_jet ρ)
  rw [he]
  unfold pair
  erw [hd]
  ext i
  fin_cases i <;> simp [circle,circleX,circleY,pair,basis] <;> ring

theorem circle_force_zero (hm : Coefficient m C) (hf : flatOutside m ρ)
    (hρ : 0 < ρ) (u : ℝ) : force m (circle ρ u) = 0 := by
  have hx := (boundary_flat hm hf hρ (circle_norm hρ u)).2
  have he := force_inner m (circle ρ u) (force m (circle ρ u))
  rw [real_inner_self_eq_norm_sq,hx,ContinuousLinearMap.zero_apply,mul_zero] at he
  exact norm_eq_zero.mp (by nlinarith)

theorem circle_area (hρ : 0 < ρ) (u : ℝ) :
    wedge (deriv (circle ρ) u) ((-((2*π)^2)) • circle ρ u) = (2*π)^3*ρ^2 := by
  have he : left (deriv (circle ρ) u) = (-(2*π)) • circle ρ u := circle_outward _ _
  rw [← left_pair,he,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,circle_norm hρ]
  ring

theorem curvature_circle (hm : Coefficient m C) (hf : flatOutside m ρ) (hρ : 0 < ρ)
    (g : ShorteningLaw m I Y P) (ht : 0 ∈ I) (hY : Y 0 = circle ρ)
    (hP : P 0 = π*ρ) (u : ℝ) :
    curvature m P Y 0 u = curvature0 m ρ u := by
  have hv : tangent Y 0 = deriv (circle ρ) := by unfold tangent; rw [hY]
  have he : deriv (tangent Y 0) u = (-((2*π)^2)) • circle ρ u := by
    rw [hv]
    exact circle_second ρ u
  have h := curvature_eq hm g ht u
  rw [he,hv,hY,circle_area hρ,circle_force_zero hm hf hρ,
    (boundary_flat hm hf hρ (circle_norm hρ u)).1,width,hP] at h
  have hz (v : Plane) : wedge v 0 = 0 := by simp [wedge]
  rw [hz,zero_div,sub_zero] at h
  rw [curvature_initial hm hf hρ]
  apply mul_left_cancel₀ (by positivity : 2*(π*ρ) ≠ 0)
  rw [h]
  have hp := Real.pi_pos
  field_simp
  <;> ring

#print axioms curvature_eq
#print axioms direction_wedge
#print axioms angle_velocity
#print axioms angle_curvature
#print axioms circle_second
#print axioms circle_force_zero
#print axioms circle_area
#print axioms curvature_circle

end Helmholtz.Concentration.Shortening.Rounding.Evolution
end
