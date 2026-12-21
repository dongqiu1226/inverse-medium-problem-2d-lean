import CnMetricClass

/-!
Lemma 2.1, lines 395, 406–412. The Hamiltonian is |p|²/m, with no factor of one half. The associated metric velocity is 2p/m. Keep this factor when passing to and from the tangent bundle.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Coarse

open Trace


open Mollify

def lift (m : Fn) (z : State) : State := (z.1,(m z.1/2) • z.2)
def project (m : Fn) (z : State) : State := (z.1,velocity m z.1 z.2)

def geodesic (m : Fn) (z : ℝ → State) :=
  ∀ t : ℝ, HasDerivAt (fun s ↦ (z s).1) (z t).2 t ∧
    HasDerivAt (fun s ↦ (z s).2) (acceleration m (z t).1 (z t).2) t

variable {m : Fn} {z : ℝ → State} {C t : ℝ}

theorem lift_project (hp : ∀ x, 0 < m x) (v : State) :
    lift m (project m v) = v := by
  refine Prod.ext rfl ?_
  change (m v.1/2) • ((2/m v.1) • v.2) = v.2
  rw [smul_smul,show m v.1/2*(2/m v.1) = 1 by have := hp v.1; field_simp,one_smul]

theorem project_lift (hp : ∀ x, 0 < m x) (v : State) :
    project m (lift m v) = v := by
  refine Prod.ext rfl ?_
  change (2/m v.1) • ((m v.1/2) • v.2) = v.2
  rw [smul_smul,show 2/m v.1*(m v.1/2) = 1 by have := hp v.1; field_simp,one_smul]

theorem lift_level (hp : ∀ x, 0 < m x) (v : State) :
    level m (lift m v) = m v.1*‖v.2‖^2/4 := by
  have h := hp v.1
  simp only [level,lift,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  field_simp
  <;> ring

theorem project_speed (hp : ∀ x, 0 < m x) (v : State) :
    m v.1*‖(project m v).2‖^2 = 4*level m v := by
  have h := lift_level hp (project m v)
  rw [lift_project hp] at h
  change level m v = m v.1*‖(project m v).2‖^2/4 at h
  linarith

theorem lift_acceleration (hp : ∀ x, 0 < m x) (v : State) :
    (m v.1/2) • acceleration m v.1 v.2 +
        (fderiv ℝ m v.1 v.2/2) • v.2 = level m (lift m v) • force m v.1 := by
  have h := hp v.1
  have he : m v.1/2 * inner ℝ v.2 (force m v.1) = fderiv ℝ m v.1 v.2/2 := by
    rw [force_inner]
    field_simp
    <;> ring
  rw [acceleration,smul_sub,smul_smul,smul_smul,he,sub_add_cancel,lift_level hp]
  congr 1
  ring

theorem lift_deriv (hd : Differentiable ℝ m)
    (hx : HasDerivAt (fun s ↦ (z s).1) (z t).2 t)
    {a : Plane} (hv : HasDerivAt (fun s ↦ (z s).2) a t) :
    HasDerivAt (fun s ↦ (lift m (z s)).2)
      ((m (z t).1/2) • a+(fderiv ℝ m (z t).1 (z t).2/2) • (z t).2) t := by
  have hh := (((hd _).hasFDerivAt.comp_hasDerivAt t hx).div_const 2).smul hv
  simpa only [Function.comp_def,lift,add_comm] using! hh

theorem geodesic.to_actual (h : geodesic m z) (hp : ∀ x, 0 < m x)
    (hd : Differentiable ℝ m) : actual m (lift m ∘ z) := by
  intro s
  obtain ⟨hx,hv⟩ := h s
  have hh := lift_deriv hd hx hv
  rw [lift_acceleration hp] at hh
  refine ⟨?_,_,hh,?_⟩
  · have he := congrArg Prod.snd (project_lift hp (z s))
    change HasDerivAt (fun t ↦ (z t).1) (project m (lift m (z s))).2 s
    rwa [he]
  intro y
  have hx' := hp (z s).1
  change inner ℝ y (level m (lift m (z s)) • force m (z s).1) =
    ‖(lift m (z s)).2‖^2 / (m (z s).1)^2 * fderiv ℝ m (z s).1 y
  rw [real_inner_smul_right,force_inner,level]
  change (‖(lift m (z s)).2‖^2/m (z s).1)*(1/m (z s).1*fderiv ℝ m (z s).1 y) = _
  ring

theorem actual.to_geodesic (h : actual m z) (hm : Bounds m C) (hd : ContDiff ℝ 1 m) :
    geodesic m (project m ∘ z) := by
  intro s
  obtain ⟨hx,hp⟩ := h.frozen hm hd s
  have hx' : HasDerivAt (fun u ↦ (project m (z u)).1) (project m (z s)).2 s := hx
  have hd' := hd.differentiable one_ne_zero
  have hv : DifferentiableAt ℝ (fun u ↦ (project m (z u)).2) s := by
    have h₀ := (hd' _).comp s hx.differentiableAt
    exact ((differentiableAt_const (2:ℝ)).div h₀ (hm.pos _).ne').smul hp.differentiableAt
  have he := lift_deriv (z := project m ∘ z) hd' hx' hv.hasDerivAt
  have hi : (fun u ↦ (lift m ((project m ∘ z) u)).2) = (fun u ↦ (z u).2) :=
    funext fun u ↦ congrArg Prod.snd (lift_project hm.pos _)
  rw [hi] at he
  have he' := he.unique hp
  have h₀ : level m (z s) = level m (z 0) :=
    energy_conserved hd' hm.pos h 0 s
  have h₁ := lift_acceleration hm.pos (project m (z s))
  rw [lift_project hm.pos,h₀] at h₁
  have h₂ := add_right_cancel (he'.trans h₁.symm)
  have h₃ := congrArg (fun v : Plane ↦ (m (z s).1/2)⁻¹ • v) h₂
  have hne : m (z s).1/2 ≠ 0 := (half_pos (hm.pos _)).ne'
  have h₄ : deriv (fun u ↦ (project m (z u)).2) s =
      acceleration m (z s).1 (project m (z s)).2 := by
    simpa only [Function.comp_apply,project,inv_smul_smul₀ hne] using h₃
  have hv' := hv.hasDerivAt
  rw [h₄] at hv'
  exact ⟨hx',hv'⟩

#print axioms lift_project
#print axioms project_lift
#print axioms lift_level
#print axioms project_speed
#print axioms lift_acceleration
#print axioms lift_deriv
#print axioms geodesic.to_actual
#print axioms actual.to_geodesic

end Helmholtz.Concentration.Shortening.Rounding.Coarse
end
