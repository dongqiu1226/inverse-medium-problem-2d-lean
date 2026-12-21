import WFB1PathCalculus
import WFB1NormalizedVelocity
import WFB2Primitive

/-!
Class C, Lemma 5.5, source/main.tex 1640–1659.
Solve the fixed-endpoint problem at the diagonal in normalized velocity
variables. The partial derivative at ρ=0 is exactly the identity.
The integral projection has zero mean, hence the right endpoint is
automatic. No radius uniform over media is asserted by the local IFT.
-/
noncomputable section
namespace Helmholtz.WFB1.Rays
open Helmholtz.Data Helmholtz.Convexity Helmholtz.WFB2.Paths
open Set Filter
open scoped Topology ContDiff unitInterval
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000

theorem diagonal_ift {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p : E} {q : F} {R : E × F → F}
    (hc : ContDiffAt ℝ 3 R (p,q)) (hz : ∀ u, R (p,u) = u-q) :
    ∃ Q : E → F, Q p = q ∧ ContDiffAt ℝ 3 Q p ∧
      (∀ᶠ x in 𝓝 p, R (x,Q x) = 0) ∧
      ∀ᶠ v in 𝓝 (p,q), R v = 0 ↔ Q v.1 = v.2 := by
  have hn : (3 : ℕ∞ω) ≠ 0 := by norm_num
  have hd := (hc.differentiableAt hn).hasFDerivAt.comp q
    (hasFDerivAt_prodMk_right (𝕜:=ℝ) p q)
  have he : R ∘ (fun x ↦ (p,x)) = fun x ↦ x-q := funext hz
  rw [he] at hd
  have hi : (fderiv ℝ R (p,q) ∘L ContinuousLinearMap.inr ℝ E F).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ F,((hasFDerivAt_id q).sub_const q).unique hd⟩
  refine ⟨hc.implicitFunction hn hi,hc.implicitFunction_apply_self hn hi,
    hc.contDiffAt_implicitFunction hn hi,?_,?_⟩
  · simpa only [hz,sub_self] using hc.eventually_apply_implicitFunction hn hi
  · simpa only [hz,sub_self] using hc.eventually_apply_eq_iff_implicitFunction hn hi

abbrev Curve := C(I,Plane)
abbrev Param := Plane × ℝ × Plane
abbrev State := Param × Curve
abbrev PhaseCurve := C(I,Plane × Plane)

def constant : Plane →L[ℝ] Curve := ContinuousLinearMap.const ℝ I

def pair (u v : Curve) : PhaseCurve :=
  ⟨fun t ↦ (u t,v t),u.continuous.prodMk v.continuous⟩

def pairMap : Curve × Curve →L[ℝ] PhaseCurve := by
  let L : Curve × Curve →ₗ[ℝ] PhaseCurve :=
    { toFun := fun p ↦ pair p.1 p.2
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine L.mkContinuous 1 (fun p ↦ ?_)
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  change ‖(p.1 t,p.2 t)‖ ≤ ‖p‖
  rw [Prod.norm_def,Prod.norm_def]
  exact max_le_max (p.1.norm_coe_le_norm _) (p.2.norm_coe_le_norm _)

def shift : Curve →L[ℝ] Curve :=
  constant.comp ((ContinuousMap.evalCLM ℝ (1:I) : Curve →L[ℝ] Plane).comp
    (integrate.comp integrate)) - integrate

theorem total_constant (a : Plane) : integrate (constant a) 1 = a := by
  rw [integrate_apply]
  change (∫ _s in (0:ℝ)..1, a) = a
  simp

theorem shift_mean_zero (v : Curve) : integrate (shift v) 1 = 0 := by
  change integrate (constant (integrate (integrate v) 1) - integrate v) 1 = 0
  rw [map_sub,ContinuousMap.sub_apply,total_constant,sub_self]

def position (z : State) : Curve := constant z.1.1 + z.1.2.1 • integrate z.2
def phase (z : State) : PhaseCurve := pairMap (position z,z.2)

def force (n : Medium) (hn : ContDiff ℝ 4 n.n) : PhaseCurve → Curve :=
  (⟨christoffel n,(christoffel_regular hn).continuous⟩ : C(Plane × Plane,Plane)).comp

def residual (n : Medium) (hn : ContDiff ℝ 4 n.n) (z : State) : Curve :=
  z.2 - (constant z.1.2.2 + z.1.2.1 • shift (force n hn (phase z)))

theorem position_regular : ContDiff ℝ 3 position := by
  have hc : ContDiff ℝ 3 constant :=
    ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=Plane) (F:=Curve) constant
  have hi : ContDiff ℝ 3 (integrate : Curve →L[ℝ] Curve) :=
    ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=Curve) (F:=Curve) integrate
  exact (hc.comp (contDiff_fst.comp contDiff_fst)).add
    ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).smul (hi.comp contDiff_snd))

theorem residual_regular {n : Medium} (hn : ContDiff ℝ 4 n.n) :
    ContDiff ℝ 3 (residual n hn) := by
  have hc : ContDiff ℝ 3 constant :=
    ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=Plane) (F:=Curve) constant
  have hi : ContDiff ℝ 3 shift :=
    ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=Curve) (F:=Curve) shift
  have hp : ContDiff ℝ 3 pairMap :=
    ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=Curve × Curve) (F:=PhaseCurve) pairMap
  have hf : ContDiff ℝ 3 (force n hn) :=
    Helmholtz.WFB1.Paths.compose_regular 3 _ (christoffel_regular hn)
  have hz : ContDiff ℝ 3 phase := hp.comp (position_regular.prodMk contDiff_snd)
  exact contDiff_snd.sub ((hc.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).add
    ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).smul (hi.comp (hf.comp hz))))

theorem endpoint_right {n : Medium} {hn : ContDiff ℝ 4 n.n} {p : Param} {q : Curve}
    (h : residual n hn (p,q) = 0) :
    position (p,q) 1 = p.1 + p.2.1 • p.2.2 := by
  have he : q = constant p.2.2 + p.2.1 • shift (force n hn (phase (p,q))) :=
    sub_eq_zero.mp h
  have hi : integrate q 1 = p.2.2 := by
    rw [he,map_add,map_smul,ContinuousMap.add_apply,ContinuousMap.smul_apply,
      total_constant,shift_mean_zero,smul_zero,add_zero]
  change p.1 + p.2.1 • integrate q 1 = _
  rw [hi]

theorem diagonal_chart {n : Medium} (hn : ContDiff ℝ 4 n.n) (x θ : Plane) :
    let p : Param := (x,0,θ)
    ∃ Q : Param → Curve, Q p = constant θ ∧ ContDiffAt ℝ 3 Q p ∧
      (∀ᶠ y in 𝓝 p, residual n hn (y,Q y) = 0 ∧
        position (y,Q y) 1 = y.1 + y.2.1 • y.2.2) ∧
      ∀ᶠ v in 𝓝 (p,constant θ), residual n hn v = 0 ↔ Q v.1 = v.2 := by
  intro p
  have hz (u : Curve) : residual n hn (p,u) = u - constant θ := by
    simp [residual,p]
    exact zero_smul ℝ (shift (force n hn (phase ((x,0,θ),u))))
  obtain ⟨Q,h₀,hq,he,hu⟩ := diagonal_ift (residual_regular hn).contDiffAt hz
  exact ⟨Q,h₀,hq,he.mono fun _ h ↦ ⟨h,endpoint_right h⟩,hu⟩

#print axioms diagonal_ift
#print axioms total_constant
#print axioms shift_mean_zero
#print axioms position_regular
#print axioms residual_regular
#print axioms endpoint_right
#print axioms diagonal_chart
end Helmholtz.WFB1.Rays
end
