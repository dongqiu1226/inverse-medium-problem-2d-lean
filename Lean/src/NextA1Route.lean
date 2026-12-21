import NextA1Trajectory
import NextA1Ready
import NextA1Plancherel
import NextA3All
import NextD1Motion

/-!
Join the two estimates along an arbitrary trajectory in one reference
fibre. The long-time constants and short-time constants are chosen
before the requested order of rapid decay. The proof uses the same
broad cutoffs, time splitting, and spatial plateau in both comparisons.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early

open Set MeasureTheory Filter LongChain
open scoped Topology Real ContDiff
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap (Physics)
open Helmholtz.Nontrapping.ShellGain.Causal
open Helmholtz.P1S4Moving (Calculus)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.Data (Medium)
open Helmholtz.HourD (Operators)
open Helmholtz.HourD.Flight (ClassAt regularized)

variable {S : Set Medium} {G G' : Set Arc.Coeff} {c u A τ T : ℝ}
  {χ «ω» α : ℝ → ℝ} {M N : ℕ} {μ : Measure Plane} [IsProbabilityMeasure μ]
  {Y : Radial.Profile} {D : Operators} {U : ClassAt} {a b S₀ k₀ K d : ℝ}
  {L F : Symbol} {l : Plane → ℝ}

variable (p : Arc.Plan S G μ c u 2 τ T (requirement 2 T c u) χ M N) {j : Fin M}

set_option maxHeartbeats 1200000 in
theorem trajectory (rules : Calculus) (H : Arc.Cohort S G c u A)
    (hτ : 0 < τ) (ht : τ ≤ earlyTime c u)
    (P : Physics Y G' D S₀ k₀ K d) (hs : 5 ≤ S₀) (hband : TimeGap.Band χ «ω» a b T)
    (hα : Split «ω» α τ T) (hl : plateau l (7/4) 2) (σ : ℝ → p.At j)
    (m₀ : MediumAt G' U (fun h => Arc.leftAt μ (p.chooseAt σ h) h) d)
    (n₀ : MediumAt G' U (fun h => Arc.rightAt μ (p.chooseAt σ h) h) d)
    (X : Leg D (fun h => Arc.leftAt μ (p.chooseAt σ h) h) χ «ω» L S₀ a b T)
    (Z : Leg D (fun h => Arc.rightAt μ (p.chooseAt σ h) h) χ «ω» F S₀ a b T) :
    ∃ C₀ : ℝ, ∀ k : ℕ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ C ≥ C₀,
      p.Step D a b j (p.chooseAt σ h) h C k := by
  classical
  let m := fun h => Arc.leftAt μ (p.chooseAt σ h) h
  let n := fun h => Arc.rightAt μ (p.chooseAt σ h) h
  let B := fun h q => Late.lateOp m n (p.B q) (p.B q) L F χ «ω» α l h
  obtain ⟨hr,ready⟩ := ready_at p j
  have ho := output p rules bilinear H le_rfl hτ ht hband hα σ hr m₀.motion n₀.motion
  obtain ⟨E,hE,he⟩ := observed p bilinear H hτ ht P hs hband hα hl σ m₀ n₀ X Z ho
  obtain ⟨x⟩ := X.exit
  obtain ⟨z⟩ := Z.exit
  have hp (q : Fin N) :
      ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ D ≥ C,
        ‖B h q‖ ≤ D ∧ ‖B h q - (B h q).comp (p.P h)‖ ≤ D*h ∧
        Late.RapidAt (p.gauge j) 2 (p.gap j) (k:ℝ) h (B h q) := by
    obtain ⟨_,hz⟩ := ho.stage q
    have hq := fits p hs q
    exact hz.long_all bilinear P hband m₀ n₀ x z hs ready
      ((p.nearby σ).mono fun _ h => h.2.1) ho.first ho.second hq hq X.fits.1 Z.fits.1
      (ho.diagonal q) (ho.localShort q) hl (hα.zero hτ) (hα.boundary ht) (pad_at p j)
  choose C hC hc using hp
  have hsum : 0 ≤ ∑ q, C q := Finset.sum_nonneg (fun q _ => (hC q).le)
  refine ⟨E+∑ q, C q,?_⟩
  intro k
  filter_upwards [he,eventually_all.mpr (fun q => hc q k)] with h he hc V hV
  have hle (q : Fin N) : C q ≤ V := by
    have h₁ : C q ≤ ∑ t, C t := Finset.single_le_sum
      (fun t _ => (hC t).le) (Finset.mem_univ q)
    linarith
  have hq (q : Fin N) := hc q V (hle q)
  exact ⟨B h,he V (by linarith),fun q => (hq q).1,fun q => (hq q).2.1,
    fun q => (hq q).2.2⟩

theorem route (rules : Calculus) (H : Arc.Cohort S G c u A)
    (hτ : 0 < τ) (ht : τ ≤ earlyTime c u)
    (P : Physics Y G' D S₀ k₀ K d) (hs : 5 ≤ S₀) (hband : TimeGap.Band χ «ω» a b T)
    (hα : Split «ω» α τ T) (hl : plateau l (7/4) 2) (fl : Arc.FlightData S G G' μ d)
    (legs : ∀ {m : ℝ → Plane → ℝ}, MediumAt G' (regularized μ G) m d →
      ∃ L : Symbol, Leg D m χ «ω» L S₀ a b T) : p.Route D a b := by
  intro j σ
  obtain ⟨⟨m₀⟩,⟨n₀⟩⟩ := p.moving fl σ
  obtain ⟨L,X⟩ := legs m₀
  obtain ⟨F,Z⟩ := legs n₀
  exact trajectory p rules H hτ ht P hs hband hα hl σ m₀ n₀ X Z

end Helmholtz.Nontrapping.ShellGain.Early
end
