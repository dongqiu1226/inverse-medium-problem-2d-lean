import HourCStaticExpansion

noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Principal Helmholtz.P1S4TubeOps Helmholtz.P1S4Propagate
open Helmholtz.P1S4Global Helmholtz.P1S4Selection Helmholtz.P1S4Resolvent
open Helmholtz.P1S4Calculus Helmholtz.P1S4Mean Helmholtz.P1S4Test
open Helmholtz.P1S4Profile Helmholtz.P1S4Exterior
open scoped InnerProduct ContDiff
namespace Helmholtz.StaticConstruction

variable {m : ℝ → Plane → ℝ} {a : Plane → ℝ} {σ : ℕ → ℝ} {K : Set Pair}
    {u w : Kernel} {B D : ℝ → Op} {χ : ℝ → ℝ} {p : Program χ}
    {T ε d b R h E t s v : ℝ} {N i : ℕ} {U : Set ℝ}


open Helmholtz.P1S4Bundle

/-- The order-zero part of the ordinary adjoint and composition
formula for a pair of smooth, real, compactly parametrized tests.
One member may have a constant exterior value. -/
def AdjointProducts : Prop :=
  ∀ (A : StaticTest) (g : Index → Pair → ℝ),
    ContDiff ℝ ∞ (Function.uncurry g) →
    (∃ R : ℝ, ∀ y ∈ A.K, Limited R (g y)) →
    ∀ᶠ C : ℝ in atTop, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ y ∈ A.K,
      let X := A.operatorAt y h
      let Y := action h (g y)
      let L := action h (A.value y * g y)
      ‖X† * Y - L‖ ≤ C * P1S4Moving.gap h ∧
      ‖Y† * X - L‖ ≤ C * P1S4Moving.gap h

namespace Family
variable (A : Family)

def dt (θ : Param) (s : ℝ) := partialTime (A.test θ) s

theorem dt_smooth : ContDiff ℝ ∞ (fun q : (Param × ℝ) × Pair => A.dt q.1.1 q.1.2 q.2) := by
  let f := fun r : ℝ => fun q : Param × Pair => A.test q.1 r q.2
  have hf : ContDiff ℝ ∞ (Function.uncurry f) := by
    have hraw : ContDiff ℝ ∞ (fun q : ℝ × Param × Pair => A.raw q.2.1 q.1 q.2.2) :=
      A.smooth.comp ((contDiff_snd.fst.prodMk contDiff_fst).prodMk contDiff_snd.snd)
    by_cases hc : A.complement = true
    · simpa only [Function.uncurry,f,test,hc,if_true] using!
        (contDiff_const (c:=(1:ℝ))).sub hraw
    simpa only [Function.uncurry,f,test,if_neg hc] using! hraw
  exact ((partial_smooth hf).comp
    (contDiff_fst.snd.prodMk (contDiff_fst.fst.prodMk contDiff_snd))).clm_apply
      (contDiff_const (c:=(1:ℝ)))

theorem dt_eq (θ : Param) (s : ℝ) :
    A.dt θ s = if A.complement then (-1:ℝ) • partialTime (A.raw θ) s
      else partialTime (A.raw θ) s := by
  funext z
  by_cases h : A.complement = true
  · have hd : DifferentiableAt ℝ (fun r => A.raw θ r z) s :=
      ((A.path_smooth θ).comp (contDiff_id.prodMk contDiff_const)).differentiable
        (by simp) s
    have he := (hd.hasDerivAt.const_sub (1:ℝ)).deriv
    simpa only [dt,partialTime,partialD,test,h,if_true,Pi.smul_apply,neg_one_smul,
      deriv] using! he
  simp only [dt,partialTime,partialD,test,if_neg h]

theorem dt_limited {θ : Param} (hk : ∀ᶠ y in 𝓝 s, Limited R (A.raw θ y)) :
    Limited R (A.dt θ s) := by
  have hr := partial_limited (A.path_smooth θ) hk
  rw [A.dt_eq]
  split
  · exact hr.smul _
  exact hr

theorem dt_support (θ : Param) (s : ℝ) (ha : A.Region θ s) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ y in 𝓝 (θ,s), Limited R (A.dt y.1 y.2) := by
  obtain ⟨R,hR,hk⟩ := A.support θ ha.1 s
  refine ⟨R,hR,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr hk] with y hy
  exact A.dt_limited ((continuous_const.prodMk continuous_id).continuousAt.eventually hy)

theorem rate_eq (hh : 0 < h) {θ : Param} (hθ : θ ∈ A.parameters) (s : ℝ) :
    A.rate h θ s = action h (A.dt θ s) := by
  obtain ⟨R,hR,hk⟩ := A.support θ hθ s
  have hu : ∀ᶠ y in 𝓝 s, Limited R (A.raw θ y) :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually hk
  have hd := action_derivative (A.path_smooth θ) hR hh hu
  have hl := partial_limited (A.path_smooth θ) hu
  rw [A.dt_eq]
  unfold rate quant
  split
  next hc =>
    rw [action_smul hh hl,neg_one_smul]
    simpa only [hc,if_true] using! (hd.const_sub (1:Op)).deriv
  next hc =>
    simpa only [if_neg hc] using! hd.deriv

theorem time_jet (θ : Param) (s : ℝ) :
    A.timePart θ s = (2:ℝ) • (A.test θ s * A.dt θ s) := by
  funext z
  have hd : DifferentiableAt ℝ (fun r => A.test θ r z) s :=
    ((A.test_smooth θ).comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by simp) s
  have hu : HasDerivAt (fun r : ℝ => (r,z)) (1,0) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s z)
  have he := (((A.square_smooth θ).differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s hu
  have hv : fderiv ℝ (A.square θ) (s,z) (1,0) =
      2 * (A.test θ s z * deriv (fun r => A.test θ r z) s) := by
    simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_assoc] using!
      he.unique (hd.hasDerivAt.pow 2)
  exact hv

theorem action_time (hh : 0 < h) {θ : Param} {s : ℝ} (hθ : A.Region θ s) :
    let L := action h (A.test θ s * A.dt θ s)
    action h (A.timePart θ s) = L + L := by
  intro L
  obtain ⟨R,_,hk⟩ := A.dt_support θ s hθ
  have hs : ContDiff ℝ ∞ (A.test θ s) :=
    (A.test_smooth θ).comp (contDiff_const.prodMk contDiff_id)
  have hl : Limited R (A.test θ s * A.dt θ s) :=
    by rw [mul_comm]; exact hk.self_of_nhds.mul hs
  rw [A.time_jet,action_smul hh hl,two_smul]

end Family

def TimeEstimate (A : Family) (C h : ℝ) :=
  ∀ θ s, A.Region θ s →
    ‖jetGram (A.quant h θ s) (A.rate h θ s) - action h (A.timePart θ s)‖ ≤ C*P1S4Moving.gap h

theorem AdjointProducts.time (law : AdjointProducts) (A : Family) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ h in 𝓝[>] (0:ℝ), TimeEstimate A C h := by
  obtain ⟨R,hR⟩ := A.uniform_near
  let g := fun y : Index => A.dt y.1 y.2
  have hk : ∀ y ∈ A.freeze.K, Limited R (g y) := by
    intro y hy
    have hh := hR y.1 y.2 hy
    exact A.dt_limited ((continuous_const.prodMk continuous_id).continuousAt.eventually hh)
  obtain ⟨C,h⟩ := (law A.freeze g A.dt_smooth ⟨R,hk⟩).exists
  filter_upwards [eventually_ge_atTop (C+C)] with E he
  filter_upwards [h,self_mem_nhdsWithin] with h hh hp θ s hθ
  have hh' : 0 < h := hp
  obtain ⟨h₁,h₂⟩ := hh (θ,s) hθ
  rw [A.rate_eq hh' hθ.1,A.action_time hh' hθ,jetGram,add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add h₂ h₁).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right he (gap_nonneg hh')

#print axioms Family.rate_eq
#print axioms Family.action_time
#print axioms AdjointProducts.time
end Helmholtz.StaticConstruction
end
