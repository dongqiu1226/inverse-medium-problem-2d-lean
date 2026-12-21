import HourFlowMiss

/- Physical kernels in Lemma 4.6. The input and output cutoffs
coincide on each diagonal Gram term. Only the first leg needs the
return-time test. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open MeasureTheory Filter Set
open scoped Real Topology ContDiff
open Helmholtz.P1S4Actual Helmholtz.P1S4Profile Helmholtz.P1S4Moving
open Helmholtz.Interfaces (Smoothing LimitUniqueness Trajectory)
open Helmholtz.P1Path (Flow)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.P1S4Reference (Approaches)
open Helmholtz.Concentration hiding Plane
open Helmholtz.Concentration.Virial Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.EscapeGraph

structure Motion (m : ℝ → Plane → ℝ) where
  flow : ℝ → Flow
  smooth : Smoothing m
  unique : LimitUniqueness m
  solves : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => flow h t z)

def footprint (b : Symbol) := Prod.fst '' tsupport (Function.uncurry b)

variable {m n : ℝ → Plane → ℝ} {w : Fn} {χ «ω» : ℝ → ℝ} {b e : Symbol}
    {S : Set Plane} {T τ r d h : ℝ} {z : Phase}

theorem footprint_compact (hb : Helmholtz.P1S4Actual.Pure b) : IsCompact (footprint b) :=
  hb.compact.isCompact.image continuous_fst

theorem field_support (hb : Helmholtz.P1S4Actual.Pure b) (hh : 0 < h)
    (m : ℝ → Plane → ℝ) (χ : ℝ → ℝ) (t : ℝ) :
    supportedPair (footprint b) (fieldKernel m b b χ h t) := by
  intro x y hn
  rcases hn with hx|hy
  · simp [fieldKernel,Helmholtz.P1S4Actual.physical,P1S4Embed.kernel,hb.fixed_zero hh hx]
  · simp [fieldKernel,Helmholtz.P1S4Actual.physical,P1S4Embed.kernel,hb.fixed_zero hh hy]

theorem field_joint (M : Motion m) (hb : Helmholtz.P1S4Actual.Pure b) (H : Profile χ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), joint (fieldKernel m b b χ h) := by
  filter_upwards [self_mem_nhdsWithin,paired_cont M.smooth H hb hb continuous_id] with h hh hc
  have hp : 0 < h := hh
  let F := fun z : ℝ × Plane × Plane => (z.2,z.1/(2*π*h))
  have hF : Continuous F := by unfold F; fun_prop
  have he (t : ℝ) : h*tau (t/(2*π*h)) = t := by unfold tau; field_simp
  have hn : (h:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  refine (continuous_const (y:=((h:ℂ)^2)⁻¹) |>.mul (hc.comp hF)).congr ?_
  intro z
  simp only [F,Pi.mul_apply,Function.comp_apply,Helmholtz.P1S4Actual.paired,id_eq,he,inv_mul_cancel_left₀ (pow_ne_zero 2 hn)]
  rfl

structure GramFields (w : Fn) (b : Symbol) (r T C h : ℝ) (W V : Kernel) : Prop where
  first : joint W
  second : joint V
  support : ∀ t, supportedPair (footprint b) (W t)
  miss : ∀ t ∈ Icc (-T) T,
    ¬ FlowNear w r t (tsupport (Function.uncurry b)) (tsupport (Function.uncurry b)) →
      ∀ x y, ‖W t x y‖ ≤ C*h
  left : ∀ t ∈ Icc (-T) T, ∀ x y, ‖W t x y‖ ≤ C*(h⁻¹)^2
  right : ∀ t ∈ Icc (-T) T, ∀ x y, ‖V t x y‖ ≤ C*(h⁻¹)^2

theorem gram_fields (calculusRules : Calculus) (M : Motion m) (N : Motion n) (H : Profile χ)
    (ha : ContDiff ℝ 1 w) (hl : Approaches m w)
    (hT : 0 ≤ T) (hd : 0 < d) (hr : 3*d ≤ r) (hz : 4*d ≤ ‖z.2‖)
    (hb : Helmholtz.P1S4Actual.Pure b) (he : Helmholtz.P1S4Actual.Pure e) (hs : near b z d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      GramFields w b r T C h (fieldKernel m b b χ h) (fieldKernel n e e χ h) := by
  obtain ⟨A,hA,ha'⟩ := physical_bound (m:=m) hb hb H
  obtain ⟨B,hB,hb'⟩ := physical_bound (m:=n) he he H
  obtain ⟨D,hD,hd'⟩ := field_miss calculusRules M.smooth M.unique M.solves ha hl hT hd hr hz hb hs H 1
  refine ⟨A+B+D,by positivity,?_⟩
  filter_upwards [field_joint M hb H,field_joint N he H,hd',self_mem_nhdsWithin]
    with h hm hn hm' hh
  have hp : 0 < h := hh
  refine ⟨hm,hn,field_support hb hp m χ,?_,?_,?_⟩
  · intro t ht hf x y
    have h₀ := hm' t ht hf x y
    rw [pow_one] at h₀
    exact h₀.trans (mul_le_mul_of_nonneg_right (by linarith) hp.le)
  · intro t _ x y
    rw [inv_pow]
    exact (ha' h hp t (x,y)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · intro t _ x y
    rw [inv_pow]
    exact (hb' h hp t (x,y)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem split_weight (hτ : 0 < τ) (hω : ContDiff ℝ 1 «ω») (h₀ : «ω» 0 = 1)
    (hw : ∀ t ∉ Icc (-T) T, «ω» t = 0) :
    ∃ α : ℝ → ℝ, Continuous α ∧ (∀ t ∈ Icc (-T) T, |t| < π*τ → α t = 1) ∧
      ContDiff ℝ 1 (shortWeight «ω» α) ∧ shortWeight «ω» α 0 = 1 ∧
      (∀ t, shortWeight «ω» α t ≠ 0 → |t| ≤ T) ∧
      ∀ t, shortWeight «ω» α t ≠ 0 → |t| ≤ 2*π*τ := by
  let a : ContDiffBump (0:ℝ) := ⟨π*τ,2*π*τ,by positivity,by nlinarith [Real.pi_pos]⟩
  have ha : a 0 = 1 := a.one_of_mem_closedBall (Metric.mem_closedBall_self a.rIn_pos.le)
  refine ⟨a,a.continuous,fun t _ ht => a.one_of_mem_closedBall ?_,
    a.contDiff.mul (hω.pow 2),by simp [shortWeight,ha,h₀],?_,?_⟩
  · simpa [Metric.mem_closedBall,Real.norm_eq_abs,a] using ht.le
  · intro t ht
    apply abs_le.mpr
    by_contra hn
    exact ht (by simp [shortWeight,hw t hn])
  intro t ht
  by_contra! hn
  have hz : a t = 0 := a.zero_of_le_dist (by simpa [Real.dist_eq,a] using hn.le)
  exact ht (by simp [shortWeight,hz])

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
