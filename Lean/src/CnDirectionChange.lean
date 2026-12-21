import CnTurnConservation
import CnCylinder

/-!
Appendix A, lines 2752–2755. Evaluate the turn form on the actual arclength-normalized tangent. The circle fixes its sign and its full-period integral.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Moser

open Trace Coarse Evolution Frenet


def signedTurn (D : Family) : Scalar := fun t u ↦ wedge (D t u) (deriv (D t) u)

variable {m : Fn} {I : Set ℝ} {Y : Family} {P : ℝ → ℝ} {ρ C t u L : ℝ}

theorem component_deriv {D : Family} (hd : ContDiffAt ℝ ∞ (joint D) (t,u))
    (i : Fin 2) : U (component D i) t u = deriv (D t) u i := by
  have hx := (space_chart hd).differentiableAt (by norm_num)
  have h := ((proj i).hasFDerivAt.comp_hasDerivAt u hx.hasDerivAt).deriv
  simpa only [Function.comp_def,proj_eval,U,component] using! h

theorem turn_abs {d : ℝ → Plane} (hd : DifferentiableAt ℝ d u) (h : ∀ s, ‖d s‖=1) :
    ‖deriv d u‖ = |wedge (d u) (deriv d u)| := by
  have hh := Coarse.norm_deriv hd.hasDerivAt
  have he : (fun s ↦ ‖d s‖^2) = (fun _ ↦ (1:ℝ)) := by ext s; simp [h]
  rw [he] at hh
  have hv : inner ℝ (d u) (deriv d u) = 0 := by
    linarith [hh.unique (hasDerivAt_const u (1:ℝ))]
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [sq_abs,wedge_square,h,hv]
  ring

theorem direction_periodic (h : Classical I Y) (ht : t ∈ I) (m : Fn) (P : ℝ → ℝ) :
    Function.Periodic (Evolution.direction m P Y t) 1 := by
  have hp := (h.embedded _ ht).periodic
  intro v
  rw [Evolution.direction,Evolution.direction,Evolution.normalize,Evolution.normalize,hp,Evolution.tangent,Evolution.tangent,
    derivative_periodic (h.immersed.diff _ ht) hp]

theorem signed_eq (hs : ContDiff ℝ ∞ m) (hm : Coefficient m C)
    (h : Classical I Y) (g : ShorteningLaw m I Y P) (ht : t ∈ I) (u : ℝ) :
    signedTurn (Evolution.direction m P Y) t u = width P t * curvature m P Y t u +
      wedge (tangent Y t u) (force m (Y t u))/2 := by
  rw [signedTurn,direction_wedge hs hm h g ht u,curvature_eq hm g ht u]
  ring

theorem start_turn (hs : ContDiff ℝ ∞ m) (hm : Coefficient m C) (hf : flatOutside m ρ)
    (hρ : 0 < ρ) (h : Classical I Y) (g : ShorteningLaw m I Y P) (ht : 0 ∈ I)
    (hY : Y 0 = circle ρ) (hP : P 0 = π*ρ) (u : ℝ) :
    signedTurn (Evolution.direction m P Y) 0 u = 2*π := by
  rw [signed_eq hs hm h g ht u,curvature_circle hm hf hρ g ht hY hP u,
    curvature_initial hm hf hρ,hY,circle_force_zero hm hf hρ,width,hP]
  simp only [wedge,PiLp.zero_apply,mul_zero,sub_zero,zero_div,add_zero]
  field_simp

theorem turn_integral (hs : ContDiff ℝ ∞ m) (hm : Coefficient m C) (hf : flatOutside m ρ)
    (hρ : 0 < ρ) (h : Classical I Y) (g : ShorteningLaw m I Y P) (hL : 0 ≤ L)
    (hi : Icc 0 L ⊆ I) (hY : Y 0 = circle ρ) (hP : P 0 = π*ρ) :
    averageU (signedTurn (Evolution.direction m P Y)) L = 2*π := by
  let d := Evolution.direction m P Y
  have hd (s : ℝ) (hs' : s ∈ Icc 0 L) (v : ℝ) :
      ContDiffAt ℝ ∞ (joint d) (s,v) := direction_smooth hs hm h g (hi hs') v
  have hc (i : Fin 2) : stripSmooth (component d i) L :=
    fun s hs' v ↦ component_smooth (hd s hs' v) i
  have hp (i : Fin 2) (s : ℝ) (hs' : s ∈ Icc 0 L) : Function.Periodic (component d i s) 1 :=
    fun v ↦ congrArg (fun a : Plane ↦ a i) (direction_periodic h (hi hs') m P v)
  have hn (s : ℝ) (hs' : s ∈ Icc 0 L) (v : ℝ) :
      (component d 0 s v)^2+(component d 1 s v)^2=1 := by
    have he := real_inner_self_eq_norm_sq (d s v)
    have h₁ : ‖d s v‖ = 1 := unit_dir hm g (hi hs') v
    rw [pair_formula,h₁,one_pow] at he
    exact (by simpa only [component,sq] using he)
  have he (s : ℝ) (hs' : s ∈ Icc 0 L) :
      turnU (component d 0) (component d 1) s = signedTurn d s := by
    funext v
    rw [turnU,component_deriv (hd s hs' v),component_deriv (hd s hs' v)]
    rfl
  have h₀ : (0:ℝ) ∈ Icc 0 L := ⟨le_rfl,hL⟩
  have h₁ := invariant hL (hc 0) (hc 1) (hp 0) (hp 1) hn
  have h₂ : signedTurn d 0 = (fun _ ↦ 2*π) :=
    funext (start_turn hs hm hf hρ h g (hi h₀) hY hP)
  unfold averageU at *
  rw [he L ⟨hL,le_rfl⟩,he 0 h₀,h₂] at h₁
  simpa [d] using h₁

#print axioms component_deriv
#print axioms turn_abs
#print axioms direction_periodic
#print axioms signed_eq
#print axioms start_turn
#print axioms turn_integral

end Helmholtz.Concentration.Shortening.Rounding.Moser
end
