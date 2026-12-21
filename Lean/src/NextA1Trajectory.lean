import NextA1Plan
import NextA2Collect

/-!
One trajectory in a reference fibre of the common plan. The light
window, the long-time graph and the inverse all use the same centre.
No subsequence-specific support or time cutoff is introduced here.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early

open Set MeasureTheory Filter
open scoped Topology Real ContDiff
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap (Physics)
open Helmholtz.Nontrapping.ShellGain.Causal
open Helmholtz.P1S4Moving (Calculus)
open Helmholtz.WFA3 (LocalShort)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.Data (Medium)
open Helmholtz.HourD (Operators)
open Helmholtz.HourD.Flight (ClassAt)

variable {S : Set Medium} {G G' : Set Arc.Coeff} {c u A ρ τ T : ℝ}
  {R : Arc.Requirement} {χ «ω» α : ℝ → ℝ} {M N : ℕ} {μ : Measure Plane}
  [IsProbabilityMeasure μ] {m n : ℝ → Plane → ℝ}
  {Y : Radial.Profile} {D : Operators} {U : ClassAt} {a b S₀ k₀ K d : ℝ}
  {L F : Symbol} {l : Plane → ℝ}

structure Output (p : Arc.Plan S G μ c u ρ τ T R χ M N) (j : Fin M)
    («ω» α : ℝ → ℝ) (m n : ℝ → Plane → ℝ) (a b : ℝ) : Prop where
  first : Range m (c/2) (2*u) (gradCap c u)
  second : Range n (c/2) (2*u) (gradCap c u)
  stage : ∀ k : Fin N, ∃ z, Late.Stage (p.z.w j) (p.gauge j) Arc.seedSet ρ τ T
    (p.z.item j).d (p.gap j) p.s m n χ «ω» α (p.B k) (p.B k) z
  localShort : ∀ k : Fin N, LocalShort m n χ (p.B k) (p.B k) (localTime c u)
  diagonal : ∀ k C, 0 ≤ C → DiagonalEstimate m n (p.B k) (p.B k) χ «ω» a b C

variable (p : Arc.Plan S G μ c u ρ τ T R χ M N) {j : Fin M}

theorem output (rules : Calculus) (pair : BilinearPlancherel)
    (H : Arc.Cohort S G c u A) (hρ : 2 ≤ ρ) (hτ : 0 < τ) (ht : τ ≤ earlyTime c u)
    (hband : TimeGap.Band χ «ω» a b T) (hα : Split «ω» α τ T)
    (σ : ℝ → p.At j) (hr : (p.z.item j).radius ≤ 1)
    (hm : Motion (fun h => Arc.leftAt μ (p.chooseAt σ h) h))
    (hn : Motion (fun h => Arc.rightAt μ (p.chooseAt σ h) h)) :
    Output p j «ω» α (fun h => Arc.leftAt μ (p.chooseAt σ h) h)
      (fun h => Arc.rightAt μ (p.chooseAt σ h) h) a b := by
  obtain ⟨h₁,h₂⟩ := orbit_bounds p H σ hr
  have hstage := stage_family (j:=j) p rules hρ hm hn hband.profile hα.toTime
    ((p.nearby σ).mono fun _ h => h.2)
  have hl := common_local p rules H hm hn hband.profile h₁ h₂
  refine ⟨h₁,h₂,hstage,hl,?_⟩
  intro k
  obtain ⟨z,hz⟩ := hstage k
  exact diagonal_at_stage pair hz (hl k) (hα.zero hτ) (hα.boundary ht) hband

theorem observed_strong (pair : BilinearPlancherel)
    (H : Arc.Cohort S G c u A) (hτ : 0 < τ) (ht : τ ≤ earlyTime c u)
    (P : Physics Y G' D S₀ k₀ K d) (hs : 5 ≤ S₀) (hband : TimeGap.Band χ «ω» a b T)
    (hα : Split «ω» α τ T) (hl : plateau l (7/4) 2) (σ : ℝ → p.At j)
    (m₀ : MediumAt G' U (fun h => Arc.leftAt μ (p.chooseAt σ h) h) d)
    (n₀ : MediumAt G' U (fun h => Arc.rightAt μ (p.chooseAt σ h) h) d)
    (X : Leg D (fun h => Arc.leftAt μ (p.chooseAt σ h) h) χ «ω» L S₀ a b T)
    (Z : Leg D (fun h => Arc.rightAt μ (p.chooseAt σ h) h) χ «ω» F S₀ a b T)
    (ho : Output p j «ω» α (fun h => Arc.leftAt μ (p.chooseAt σ h) h)
      (fun h => Arc.rightAt μ (p.chooseAt σ h) h) a b) :
    let m := fun h => Arc.leftAt μ (p.chooseAt σ h) h
    let n := fun h => Arc.rightAt μ (p.chooseAt σ h) h
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ C ≥ E,
      StrongObserved S₀ p.B χ (m h) (n h) D μ (p.chooseAt σ h) a b h C
        (fun k => Late.lateOp m n (p.B k) (p.B k) L F χ «ω» α l h) := by
  exact finite_strong (i:=p.chooseAt σ) (μ:=μ) pair P hband m₀ n₀ X Z
    (half_pos H.lower) (by linarith [H.upper,H.lower]) (by linarith [H.cap] : 1 ≤ 2*u)
    ((p.nearby σ).mono fun _ h => h.1.1) (Eventually.of_forall fun _ => ⟨rfl,rfl⟩)
    (fits p hs) p.cover.inside (p.cover.windows hband.profile) ho.localShort ho.diagonal
    hl hα.smooth (hα.zero hτ) (hα.boundary ht)

theorem observed (pair : BilinearPlancherel)
    (H : Arc.Cohort S G c u A) (hτ : 0 < τ) (ht : τ ≤ earlyTime c u)
    (P : Physics Y G' D S₀ k₀ K d) (hs : 5 ≤ S₀) (hband : TimeGap.Band χ «ω» a b T)
    (hα : Split «ω» α τ T) (hl : plateau l (7/4) 2) (σ : ℝ → p.At j)
    (m₀ : MediumAt G' U (fun h => Arc.leftAt μ (p.chooseAt σ h) h) d)
    (n₀ : MediumAt G' U (fun h => Arc.rightAt μ (p.chooseAt σ h) h) d)
    (X : Leg D (fun h => Arc.leftAt μ (p.chooseAt σ h) h) χ «ω» L S₀ a b T)
    (Z : Leg D (fun h => Arc.rightAt μ (p.chooseAt σ h) h) χ «ω» F S₀ a b T)
    (ho : Output p j «ω» α (fun h => Arc.leftAt μ (p.chooseAt σ h) h)
      (fun h => Arc.rightAt μ (p.chooseAt σ h) h) a b) :
    let m := fun h => Arc.leftAt μ (p.chooseAt σ h) h
    let n := fun h => Arc.rightAt μ (p.chooseAt σ h) h
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ C ≥ E,
      Late.Observed p.B χ (m h) (n h) D μ (p.chooseAt σ h) a b h C
        (fun k => Late.lateOp m n (p.B k) (p.B k) L F χ «ω» α l h) := by
  exact finite_observed (i:=p.chooseAt σ) (μ:=μ) pair P hband m₀ n₀ X Z
    (half_pos H.lower) (by linarith [H.upper,H.lower]) (by linarith [H.cap] : 1 ≤ 2*u)
    ((p.nearby σ).mono fun _ h => h.1.1) (Eventually.of_forall fun _ => ⟨rfl,rfl⟩)
    (fits p hs) p.cover.inside (p.cover.windows hband.profile) ho.localShort ho.diagonal
    hl hα.smooth (hα.zero hτ) (hα.boundary ht)

end Helmholtz.Nontrapping.ShellGain.Early
end
