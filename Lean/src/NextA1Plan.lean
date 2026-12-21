import NextA1Finite
import NextA1NoReturn
import NextA2Plan

/-!
The common physical clock and the pointwise trajectory input for one
reference centre. Its C¹ radius controls the first derivatives only.
The supports from the output cover may be arbitrarily narrow.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early

open Set MeasureTheory Filter
open scoped Topology Real ContDiff
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.ShellGain.Causal
open Helmholtz.Concentration.Virial (C1Close)
open Helmholtz.P1S4Moving (Calculus)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.WFA3 (LocalShort)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.Data (Medium)

variable {S : Set Medium} {G : Set Arc.Coeff} {c u A ρ τ T : ℝ}
  {R : Arc.Requirement} {χ «ω» α : ℝ → ℝ} {M N : ℕ} {μ : Measure Plane}
  [IsProbabilityMeasure μ] {m n : ℝ → Plane → ℝ}

def gradCap (c u : ℝ) := max u (1/c)+1

def earlyTime (c u : ℝ) := duration (c/2) (2*u) (gradCap c u) (1/8) 4 1 / 2

def localTime (c u : ℝ) := duration (c/2) (2*u) (gradCap c u) (1/8) 4 1 / (2*π)

theorem grad_pos (hu : 0 < u) (c : ℝ) : 0 < gradCap c u := by
  unfold gradCap
  exact add_pos (hu.trans_le (le_max_left _ _)) zero_lt_one

theorem early_pos (hc : 0 < c) (hu : 0 < u) : 0 < earlyTime c u :=
  half_pos (duration_pos (half_pos hc) (by positivity) (grad_pos hu c)
    (by norm_num) (by norm_num) (by norm_num))

structure Split («ω» α : ℝ → ℝ) (τ T : ℝ) : Prop extends Late.Time «ω» α τ T where
  stop : ∀ t, shortWeight «ω» α t ≠ 0 → |t| ≤ 2*τ

theorem choose_split (hω : TimeGap.Clock «ω» T) (hτ : 0 < τ) :
    ∃ α : ℝ → ℝ, Split «ω» α τ T := by
  let a : ContDiffBump (0:ℝ) := ⟨τ,2*τ,hτ,by linarith⟩
  refine ⟨a,⟨hω,a.contDiff,?_⟩,?_⟩
  · intro t ht
    exact a.one_of_mem_closedBall (by simpa [Real.dist_eq,Metric.mem_closedBall,a] using ht.le)
  intro t ht
  by_contra! hn
  have hz : a t = 0 := a.zero_of_le_dist (by simpa [Real.dist_eq,a] using hn.le)
  exact ht (by simp [shortWeight,hz])

theorem Split.zero (H : Split «ω» α τ T) (ht : 0 < τ) : shortWeight «ω» α 0 = 1 := by
  simp [shortWeight,H.clock.unit,H.flat 0 (by simpa using ht)]

theorem Split.boundary (H : Split «ω» α τ T) (ht : τ ≤ earlyTime c u)
    (t : ℝ) (hne : shortWeight «ω» α t ≠ 0) : |t| ≤ 2*π*localTime c u := by
  unfold localTime
  rw [← mul_div_assoc,mul_div_cancel_left₀ _ (by positivity : (2:ℝ)*π ≠ 0)]
  unfold earlyTime at ht
  linarith [H.stop t hne]

variable (p : Arc.Plan S G μ c u ρ τ T R χ M N) {j : Fin M}

theorem orbit_bounds (H : Arc.Cohort S G c u A) (σ : ℝ → p.At j)
    (hr : (p.z.item j).radius ≤ 1) :
    let m := fun h => Arc.leftAt μ (p.chooseAt σ h) h
    let n := fun h => Arc.rightAt μ (p.chooseAt σ h) h
    Range m (c/2) (2*u) (gradCap c u) ∧ Range n (c/2) (2*u) (gradCap c u) := by
  have hd {v : Plane → ℝ} (hv : C1Close v (p.z.w j) (p.z.item j).radius) (x : Plane) :
      ‖fderiv ℝ v x‖ ≤ gradCap c u := by
    have hb := (H.bounds (p.z.mem j)).grad x
    unfold gradCap
    linarith [(hv x).2,norm_sub_norm_le (fderiv ℝ v x) (fderiv ℝ (p.z.w j) x)]
  exact ⟨(p.nearby σ).mono fun _ he x => ⟨he.1.1.left x,hd he.2.1 x⟩,
    (p.nearby σ).mono fun _ he x => ⟨he.1.1.right x,hd he.2.2 x⟩⟩

theorem stage_family (rules : Calculus) (hρ : 2 ≤ ρ)
    (hm : Motion m) (hn : Motion n) (hχ : Profile χ) (ht : Late.Time «ω» α τ T)
    (hclose : ∀ᶠ h in 𝓝[>] (0:ℝ), C1Close (m h) (p.z.w j) (p.z.item j).radius ∧
      C1Close (n h) (p.z.w j) (p.z.item j).radius) :
    ∀ k : Fin N, ∃ z, Late.Stage (p.z.w j) (p.gauge j) Arc.seedSet ρ τ T (p.z.item j).d
      (p.gap j) p.s m n χ «ω» α (p.B k) (p.B k) z := by
  have hnear {v : Plane → ℝ} (hv : C1Close v (p.z.w j) (p.z.item j).radius) :
      C1Close v (p.z.w j) (p.z.item j).d :=
    fun x => ⟨(hv x).1.trans (p.z.item j).within,(hv x).2.trans (p.z.item j).within⟩
  intro k
  obtain ⟨z,hz,hk⟩ := p.cover.close k
  exact ⟨z,rules,⟨hm⟩,⟨hn⟩,hclose.mono (fun _ h => ⟨hnear h.1,hnear h.2⟩),
    hχ,ht,p.window j,hz,(Arc.seed_spatial z hz).trans hρ,p.cover.pure k,p.cover.pure k,
    fun x hx => (p.cover.inside k x hx).trans (by linarith),hk,hk⟩

theorem common_local (rules : Calculus) (H : Arc.Cohort S G c u A)
    (hm : Motion m) (hn : Motion n) (hχ : Profile χ)
    (hm' : Range m (c/2) (2*u) (gradCap c u))
    (hn' : Range n (c/2) (2*u) (gradCap c u)) :
    ∀ k : Fin N, LocalShort m n χ (p.B k) (p.B k) (localTime c u) := by
  have hu := H.lower.trans_le H.upper
  intro k
  have hw := p.cover.cuts hχ k
  exact uniform_local rules hm hn (half_pos H.lower) (by positivity) (grad_pos hu c)
    hm' hn' hχ hw (fun x η h => (hw.annuli x η η h h).2.1)

theorem fits (hS : 5 ≤ A) : ∀ k : Fin N, Fits A (p.B k) :=
  fun k => ⟨p.cover.pure k,fun x hx => by linarith [p.cover.inside k x hx]⟩

end Helmholtz.Nontrapping.ShellGain.Early
end
