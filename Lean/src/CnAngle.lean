import CnClock

/-!
Appendix A. A smooth local angle for an actual unit tangent. The
additive constant may jump by a multiple of 2π between neighborhoods.
Only the two trigonometric coordinates and derivatives are used.
-/
noncomputable section
open Set Filter
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening.Frenet
namespace Helmholtz.Concentration.Shortening.Rounding.Evolution

theorem angle_seed {x y : ℝ} (h : x^2+y^2 = 1) :
    ∃ a : ℝ, Real.cos a = x ∧ Real.sin a = y := by
  have hx : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hx' : x ≤ 1 := by nlinarith [sq_nonneg y]
  let a := Real.arccos x
  have hc : Real.cos a = x := Real.cos_arccos hx hx'
  have hs : (Real.sin a-y)*(Real.sin a+y) = 0 := by
    have hu := Real.sin_sq_add_cos_sq a
    rw [hc] at hu
    nlinarith
  rcases mul_eq_zero.mp hs with h₀ | h₀
  · exact ⟨a,hc,sub_eq_zero.mp h₀⟩
  · exact ⟨-a,by rw [Real.cos_neg,hc],by rw [Real.sin_neg]; linarith⟩

theorem angle_branch {c s : ℝ} (hc : 0 < c) (h : c^2+s^2 = 1) :
    Real.cos (Real.arctan (s/c)) = c ∧ Real.sin (Real.arctan (s/c)) = s := by
  let t := Real.arctan (s/c)
  have hp : 0 < Real.cos t := by unfold t; rw [Real.cos_arctan]; positivity
  have ht : Real.sin t / Real.cos t = s/c := by
    rw [← Real.tan_eq_sin_div_cos]
    exact Real.tan_arctan _
  have he := (div_eq_div_iff hp.ne' hc.ne').mp ht
  have hu : Real.cos t^2 = c^2 := by
    have hs := congrArg (fun z : ℝ => z^2) he
    simp only [mul_pow] at hs
    linear_combination c^2*(Real.sin_sq_add_cos_sq t) - Real.cos t^2*h - hs
  have hf := (sq_eq_sq₀ hp.le hc.le).mp hu
  rw [hf] at he
  exact ⟨hf,mul_right_cancel₀ hc.ne' he⟩

theorem norm_components {v : Plane} (h : ‖v‖ = 1) : v 0 ^ 2 + v 1 ^ 2 = 1 := by
  have hs := pair_formula v v
  rw [real_inner_self_eq_norm_sq,h] at hs
  nlinarith

def polar (a : ℝ) (v w : Plane) := a + Real.arctan (wedge v w / inner ℝ v w)

theorem polar_value {a : ℝ} {v w : Plane} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hc : Real.cos a = v 0) (hs : Real.sin a = v 1) (hp : 0 < inner ℝ v w) :
    Real.cos (polar a v w) = w 0 ∧ Real.sin (polar a v w) = w 1 := by
  have hi : inner ℝ v w ^ 2 + wedge v w ^ 2 = 1 := by
    rw [wedge_square,hv,hw]
    ring
  obtain ⟨h₁,h₂⟩ := angle_branch hp hi
  rw [polar,Real.cos_add,Real.sin_add,h₁,h₂,hc,hs,pair_formula,wedge]
  constructor
  · linear_combination w 0 * norm_components hv
  · linear_combination w 1 * norm_components hv

theorem component_smooth {f : Family} {t u : ℝ}
    (h : ContDiffAt ℝ ∞ (joint f) (t,u)) (i : Fin 2) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => f z.1 z.2 i) (t,u) := by
  have hc := (proj i).contDiff.contDiffAt.comp (t,u) h
  simpa only [Function.comp_def,joint,proj_eval] using hc

theorem polar_smooth (a : ℝ) (v : Plane) {f : Family} {t u : ℝ}
    (h : ContDiffAt ℝ ∞ (joint f) (t,u)) (hp : 0 < inner ℝ v (f t u)) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => polar a v (f z.1 z.2)) (t,u) := by
  have hc : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => inner ℝ v (f z.1 z.2)) (t,u) :=
    contDiffAt_const.inner ℝ h
  have hs : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => wedge v (f z.1 z.2)) (t,u) :=
    (contDiffAt_const.mul (component_smooth h 1)).sub
      (contDiffAt_const.mul (component_smooth h 0))
  exact contDiffAt_const.add (Real.contDiff_arctan.contDiffAt.comp (t,u) (hs.div hc hp.ne'))

/-- The angle is needed only in an actual open neighborhood of the
regular point. This avoids assuming a periodic angle lift. -/
theorem local_angle {f : Family} {t u : ℝ}
    (hsmooth : ∀ᶠ z in 𝓝 (t,u), ContDiffAt ℝ ∞ (joint f) z)
    (hn : ∀ᶠ z in 𝓝 (t,u), ‖joint f z‖ = 1) :
    ∃ θ : Scalar, (∀ᶠ z in 𝓝 (t,u), ContDiffAt ℝ ∞ (unpair θ) z) ∧
      ∀ᶠ z in 𝓝 (t,u), Real.cos (θ z.1 z.2) = f z.1 z.2 0 ∧
        Real.sin (θ z.1 z.2) = f z.1 z.2 1 := by
  have h := hsmooth.self_of_nhds
  let v := f t u
  have hv : ‖v‖ = 1 := hn.self_of_nhds
  obtain ⟨a,hc,hs⟩ := angle_seed (norm_components hv)
  have hp : 0 < inner ℝ v (joint f (t,u)) := by
    change 0 < inner ℝ v v
    rw [real_inner_self_eq_norm_sq,hv]
    norm_num
  have he : ContinuousAt (fun z => inner ℝ v (joint f z)) (t,u) :=
    continuousAt_const.inner h.continuousAt
  refine ⟨fun r s => polar a v (f r s),?_,?_⟩
  · filter_upwards [hsmooth,he.eventually (Ioi_mem_nhds hp)] with z hz hpos
    exact polar_smooth a v (t := z.1) (u := z.2) hz hpos
  filter_upwards [hn,he.eventually (Ioi_mem_nhds hp)] with z hz hpos
  exact polar_value hv hz hc hs hpos

#print axioms angle_seed
#print axioms angle_branch
#print axioms norm_components
#print axioms polar_value
#print axioms component_smooth
#print axioms polar_smooth
#print axioms local_angle

end Helmholtz.Concentration.Shortening.Rounding.Evolution
end
