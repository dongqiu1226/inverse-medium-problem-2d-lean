import RawModuli
import PhysicalWindows

/- The two upper estimates use raw function norms and separate physical
representatives. The choice of the constant precedes K and the pair.
The small-ball threshold and the sharp estimates are independent of the
particular physical solution on that ball. -/
noncomputable section
namespace Helmholtz.Main.WindowAudit
open Set Filter MeasureTheory
open scoped ENNReal
open Helmholtz.Data Helmholtz.HourD
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Simple (psi2 psiInf effectiveRadius)
open Helmholtz.Simple.Diff (regular)
open Helmholtz.Simple.Diff.Regularization (SimpleLimits differentiableMedia)
open Helmholtz.Simple.Diff.LowerAudit (PhysicalSharp)
open Helmholtz.Simple.Diff.LowerAudit.Coefficients
open Helmholtz.P1S5Flow (smallClass)
open Helmholtz2D.Radius (radius)
set_option maxHeartbeats 3600000

def singleAndMean : Prop :=
  ∀ (l : ℕ) (β : ℝ), 0 < β → β ≤ 1 → 5 ≤ (l:ℝ)+β →
    let m := (l:ℝ)+β
    ∀ S : Set Medium, (∃ M : ℝ, 0 ≤ M ∧ S ⊆ regular l β M) → SimpleLimits S →
      ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ, 2 ≤ K → ∀ u ∈ S, ∀ v ∈ S, ∀ G H : Forward,
        ForwardProblem {u} G → ForwardProblem {v} H →
        let e := observedError G H u v
        IntegrableOn e (Data.band K) ∧
        (∀ k ∈ Data.band K,
          distance 2 u.n v.n ≤ C * psi2 m K (e k) K ∧
          distance ∞ u.n v.n ≤ C * psiInf m K (e k) K) ∧
        (∀ δ : ℝ, 0 < δ → Data.mean e K ≤ δ →
          distance 2 u.n v.n ≤ C * psi2 m K δ (radius K δ) ∧
          distance ∞ u.n v.n ≤ C * psiInf m K δ (radius K δ)) ∧
        (Data.mean e K = 0 → u = v)

def sharp : Prop :=
    ∃ η : ℝ, 0 < η ∧ ∀ (l : ℕ) (α r : ℝ), 0 < α → α ≤ 1 →
      5 ≤ (l:ℝ)+α → 0 < r → r ≤ η →
      ∀ D d : ℝ, 0 < D → 0 < d →
      let m := (l:ℝ)+α
      ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ K : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ K^(-d) →
      ∀ G : Forward, ForwardProblem (smallClass l α r) G →
        bounds l α r 2 G K δ D
          (a*psi2 m K δ (effectiveRadius K δ)) (C*psi2 m K δ (effectiveRadius K δ))
          (a*psi2 m K δ K) (C*psi2 m K δ K) ∧
        bounds l α r ∞ G K δ D
          (a*psiInf m K δ (effectiveRadius K δ)) (C*psiInf m K δ (effectiveRadius K δ))
          (a*psiInf m K δ K) (C*psiInf m K δ K)

theorem raw_upper (h : IndependentCosts) : singleAndMean := by
  dsimp only [singleAndMean]
  intro l α ha hv hm S M simple
  obtain ⟨C,hC,est⟩ := h l α ha hv hm S M simple
  refine ⟨C,hC,?_⟩
  intro K hK u hu v hv' G J hg hj
  simpa only [distance_two,distance_top] using est K hK u hu v hv' G J hg hj

structure Results (F : Forward) : Prop where
  physical : ForwardProblem differentiableMedia F
  upper : singleAndMean
  optimal : sharp
  instability : ∀ ε : ℝ, 0 < ε → critical ε F
  fixed : ∀ ε p θ : ℝ, 0 < ε → 0 < p → 0 < θ → background ε p θ F

theorem read {H : Radial.Profile} {F : Forward} (c : ClassicalFacts H)
    (s : SectionOne F) (hs : PhysicalSharp F) : Results F :=
  ⟨s.results.physical, raw_upper s.simple_costs, physical_moduli c hs,
    fun _ he => critical_valid c s he, fun _ _ _ he hp ht => background_valid c s he hp ht⟩

#print axioms read
end Helmholtz.Main.WindowAudit
end
