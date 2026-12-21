import CnClassical

/-!
Appendix A. Recover the forced Hamilton equation from the
constant-speed parametrization of a classical surface flow. The
parameter u is periodic with period one. Its Hamilton counterpart
is s=P(t)u, of period equal to half the metric length.
-/
noncomputable section
open Set Filter
open scoped Topology ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Evolution

def coordinates (P : ℝ → ℝ) (Y : Family) : Family :=
  fun t s => Y t (s/P t)

def momentum (m : Fn) (P : ℝ → ℝ) (Y : Family) : Family :=
  fun t u => (m (Y t u)/(2*P t)) • tangent Y t u

def appliedForce (m : Fn) (P : ℝ → ℝ) (Y : Family) : Family :=
  fun t u => (1/P t) • deriv (momentum m P Y t) u - force m (Y t u)

def vDerivative (Y : Family) (P : ℝ → ℝ) : Family :=
  fun t u => (1/P t) • deriv (velocityAt Y t) u

variable {m : Fn} {I : Set ℝ} {P : ℝ → ℝ} {Y : Family} {t : ℝ} {C : ℝ}

theorem coordinates_at (Y : Family) (hp : 0 < P t) (u : ℝ) :
    coordinates P Y t (P t*u) = Y t u := by
  rw [coordinates,mul_div_cancel_left₀ _ hp.ne']

theorem coordinates_derivative (Y : Family) (P : ℝ → ℝ) (s t : ℝ)
    (h : DifferentiableAt ℝ (Y t) (s/P t)) :
    HasDerivAt (coordinates P Y t) ((1/P t) • deriv (Y t) (s/P t)) s :=
  h.hasDerivAt.scomp s ((hasDerivAt_id' s).div_const (P t))

theorem point_set (Y : Family) (hp : 0 < P t) :
    Set.range (coordinates P Y t) = Set.range (Y t) := by
  ext z
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨s/P t,rfl⟩
  · rintro ⟨u,rfl⟩
    exact ⟨P t*u,coordinates_at _ hp _⟩

theorem derivative_periodic {g : ℝ → Plane} (hg : Differentiable ℝ g)
    (hp : Function.Periodic g 1) (u : ℝ) : deriv g (u+1) = deriv g u := by
  have h₀ := (hg (u+1)).hasDerivAt.scomp u ((hasDerivAt_id' u).add_const 1)
  have h₁ : HasDerivAt g (deriv g (u+1)) u := by
    have he : (fun s : ℝ => g (s+1)) = g := funext hp
    simpa only [Function.comp_def,he,one_smul] using h₀
  exact h₁.unique (hg u).hasDerivAt

theorem coordinates_repeated {W : Family} (hw : Function.Periodic (W t) 1)
    (hp : 0 < P t) : Function.Periodic (coordinates P W t) (P t) := by
  intro s
  rw [coordinates,coordinates,add_div,div_self hp.ne',hw]

theorem momentum_derivative (hm : Coefficient m C) (h : Classical I Y)
    (ht : t ∈ I) (P : ℝ → ℝ) (u : ℝ) :
    HasDerivAt (momentum m P Y t)
      ((fderiv ℝ m (Y t u) (tangent Y t u)/(2*P t)) • tangent Y t u +
        (m (Y t u)/(2*P t)) • deriv (tangent Y t) u) u := by
  have hd := (hm.diff _).hasFDerivAt.comp_hasDerivAt u (h.along ht u)
  rw [add_comm]
  exact (hd.div_const (2*P t)).smul (h.twice ht u)

theorem momentum_periodic (h : Classical I Y) (ht : t ∈ I) (m : Fn) (P : ℝ → ℝ) :
    Function.Periodic (momentum m P Y t) 1 := by
  have hp := (h.embedded _ ht).periodic
  intro u
  rw [momentum,momentum,hp,tangent,tangent,derivative_periodic (h.immersed.diff _ ht) hp]

theorem force_periodic (hm : Coefficient m C) (h : Classical I Y)
    (ht : t ∈ I) (P : ℝ → ℝ) : Function.Periodic (appliedForce m P Y t) 1 := by
  have hd (u : ℝ) := (momentum_derivative hm h ht P u).differentiableAt
  intro u
  rw [appliedForce,appliedForce,derivative_periodic hd (momentum_periodic h ht m P),
    (h.embedded _ ht).periodic u]

theorem force_cont (hm : Coefficient m C) (h : Classical I Y)
    (ht : t ∈ I) (P : ℝ → ℝ) : Continuous (appliedForce m P Y t) := by
  have hs := (h.embedded _ ht).smooth
  have ht' : ContDiff ℝ ∞ (tangent Y t) :=
    contDiff_iff_contDiffAt.mpr (fun u => space_chart (h.tangent t ht u))
  have hd : Continuous (fderiv ℝ (tangent Y t)) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    have hcd : ContDiffAt ℝ 1 (fderiv ℝ (tangent Y t)) u :=
      ht'.contDiffAt.fderiv_right (by
        have hl (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top
        exact hl 2)
    exact hcd.continuousAt
  have h₁ : Continuous (deriv (tangent Y t)) := hd.clm_apply continuous_const
  have h₂ : Continuous (fderiv ℝ m) := by
    have hl : LipschitzWith ⟨C,hm.cp.le⟩ (fderiv ℝ m) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simpa only [dist_eq_norm] using! hm.lip x y
    exact hl.continuous
  have h₃ : Continuous (fun u => m (Y t u)) := hm.diff.continuous.comp hs.continuous
  have h₄ : Continuous (fun u => force m (Y t u)) :=
    (hm.field_cont.comp (hs.continuous.prodMk hs.continuous)).snd
  have h₅ : Continuous (fun u => fderiv ℝ m (Y t u) (tangent Y t u)) :=
    (h₂.comp hs.continuous).clm_apply ht'.continuous
  unfold appliedForce
  simp_rw [fun u => (momentum_derivative hm h ht P u).deriv]
  exact ((continuous_const (y := 1/P t)).smul (((h₅.div_const (2*P t)).smul ht'.continuous).add
    ((h₃.div_const (2*P t)).smul h₁))).sub h₄

theorem momentum_shell (hm : Coefficient m C) (h : ShorteningLaw m I Y P)
    (ht : t ∈ I) (u : ℝ) :
    ‖momentum m P Y t u‖^2 = m (Y t u) := by
  have hp := h.positive _ ht
  rw [momentum,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,div_pow]
  have hh := h.unit t ht u
  field_simp
  <;> linear_combination m (Y t u) * hh

theorem force_is_curvature (hm : Coefficient m C) (h : Classical I Y)
    (g : ShorteningLaw m I Y P) (ht : t ∈ I) (u : ℝ) :
    (1/(2*m (Y t u))) • appliedForce m P Y t u = naturalCurvature m Y P t u := by
  have hp := g.positive _ ht
  have hx := hm.pos (Y t u)
  have hq : ‖tangent Y t u‖^2 = (2*P t)^2/m (Y t u) := by
    rw [eq_div_iff hx.ne',mul_comm]
    exact g.unit _ ht u
  rw [appliedForce,(momentum_derivative hm h ht P u).deriv,
    naturalCurvature,Mollify.acceleration,hq,force_inner]
  ext i
  simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  field_simp
  <;> ring

theorem material_vector (hm : Coefficient m C) (hp : 0 < P t) (Y : Family) (u : ℝ) :
    materialTangent m P (coordinates P Y) (coordinates P (momentum m P Y)) u t =
      tangent Y t u := by
  rw [materialTangent,position,coordinates_at _ hp,coordinates_at _ hp,
    momentum,smul_smul]
  have hx := hm.pos (Y t u)
  rw [show (2*P t/m (Y t u))*(m (Y t u)/(2*P t)) = 1 by field_simp,one_smul]

#print axioms coordinates_at
#print axioms coordinates_derivative
#print axioms point_set
#print axioms derivative_periodic
#print axioms coordinates_repeated
#print axioms momentum_derivative
#print axioms momentum_periodic
#print axioms force_periodic
#print axioms force_cont
#print axioms momentum_shell
#print axioms force_is_curvature
#print axioms material_vector

end Helmholtz.Concentration.Shortening.Rounding.Evolution
end
