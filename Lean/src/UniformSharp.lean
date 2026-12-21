import DirectFive

/- The radius, thresholds and constants are chosen before any
representative, any frequency subset, or the choice of data test. -/
noncomputable section
namespace Helmholtz.Main.WindowAudit
open Set Filter MeasureTheory
open scoped ENNReal
open Helmholtz.Data Helmholtz.HourD
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Simple (psi2 psiInf effectiveRadius)
open Helmholtz.Simple.Diff
open Helmholtz.Simple.Diff.Regularization (regular_inclusion Agrees differentiableMedia)
open Helmholtz.Simple.Diff.LowerAudit
open Helmholtz.Simple.Diff.LowerAudit.Coefficients
open Helmholtz.P1S5Flow
open Helmholtz.Interfaces (SimpleFamily)
set_option maxHeartbeats 4600000

def physicalPair (S : Set Medium) (p : ℝ≥0∞) (K δ D L L' : ℝ) : Prop :=
  ∃ u ∈ S, ∃ v ∈ S, L ≤ distance p u.n v.n ∧
    (Real.exp (-(D*K)) ≤ δ → L' ≤ distance p u.n v.n) ∧
    ∀ G H : Forward, ForwardProblem {u} G → ForwardProblem {v} H →
      let e := observedError G H u v
      (∀ k ∈ Data.band K, e k ≤ δ) ∧ Data.mean e K ≤ δ ∧
      ∀ I : Set ℝ, I.Nonempty → I ⊆ Data.band K → maximum e I ≤ δ

theorem independent_sample {F : Forward} {S : Set Medium}
    {K δ D L L' : ℝ} {p : ℝ≥0∞} {J : Medium → Medium → ℝ}
    (phys : ForwardProblem S F) (hd : S ⊆ differentiableMedia)
    (unique : ∀ T ⊆ differentiableMedia, ∀ G : Forward, ForwardProblem T G → Agrees T F G)
    (hk : 0 < K) (hj : ∀ u v : Medium, distance p u.n v.n = J u v)
    (h : CommonSample S J K δ D L L') : physicalPair S p K δ D L L' := by
  obtain ⟨u,hu,v,hv,lo,mid,sample⟩ := h
  obtain ⟨test,avg,sub⟩ := sample F phys
  refine ⟨u,hu,v,hv,lo.trans_eq (hj u v).symm,fun ht => (mid ht).trans_eq (hj u v).symm,?_⟩
  intro G H g t
  have eq (k) (h : k ∈ Data.band K) :
      mismatch F u v k = observedError G H u v k := by
    have hpos : 0 < k := (half_pos hk).trans_le h.1
    have eg := unique {u} (singleton_subset_iff.mpr (hd hu)) G g u (mem_singleton u) k hpos
    have eh := unique {v} (singleton_subset_iff.mpr (hd hv)) H t v (mem_singleton v) k hpos
    rw [mismatch,observedError,eg,eh]
  refine ⟨fun k h => (eq k h).symm.trans_le (test k h),?_,?_⟩
  · have av : Data.mean (mismatch F u v) K = Data.mean (observedError G H u v) K := by
      unfold Data.mean
      apply congrArg (2/K * ·)
      exact setIntegral_congr_fun measurableSet_Icc eq
    exact av.symm.trans_le avg
  intro I ne inc
  have ei : mismatch F u v '' I = observedError G H u v '' I :=
    Set.image_congr (fun k h => eq k (inc h))
  exact (congrArg sSup ei).symm.trans_le (sub I ne inc)

def uniformSharp (F : Forward) : Prop :=
  ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧ ∀ (l : ℕ) (α r : ℝ), 0 < α → α ≤ 1 →
    5 ≤ (l:ℝ)+α → 0 < r → r ≤ η →
    let S := smallClass l α r
    SimpleFamily S ∧ ForwardProblem S F ∧ Medium.n '' S = paperBall l α r ∧
    (∀ n ∈ paperBall l α r, ∃! u : Medium, u ∈ S ∧ u.n = n) ∧
    ∀ D d : ℝ, 0 < D → 0 < d →
    let m := (l:ℝ)+α
    ∃ a C b : ℝ, 0 < a ∧ 0 < C ∧ 0 < b ∧ ∀ᶠ K : ℝ in atTop, 2 ≤ K ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ K^(-d) →
        physicalPair S 2 K δ D (b*psi2 m K δ (effectiveRadius K δ)) (b*psi2 m K δ K) ∧
        physicalPair S ∞ K δ D (b*psiInf m K δ (effectiveRadius K δ)) (b*psiInf m K δ K) ∧
        ∀ G : Forward, ForwardProblem S G →
          bounds l α r 2 G K δ D
            (a*psi2 m K δ (effectiveRadius K δ)) (C*psi2 m K δ (effectiveRadius K δ))
            (a*psi2 m K δ K) (C*psi2 m K δ K) ∧
          bounds l α r ∞ G K δ D
            (a*psiInf m K δ (effectiveRadius K δ)) (C*psiInf m K δ (effectiveRadius K δ))
            (a*psiInf m K δ K) (C*psiInf m K δ K)

theorem common_threshold {F : Forward} {H : Radial.Profile}
    (c : ClassicalFacts H)
    (unique : ∀ T ⊆ differentiableMedia, ∀ G : Forward, ForwardProblem T G → Agrees T F G)
    (prior : PhysicalSharp F) : uniformSharp F := by
  obtain ⟨s,hs,hsharp⟩ := physical_moduli c prior
  obtain ⟨t,ht,ht',data⟩ := prior
  refine ⟨min s t,lt_min hs ht,(min_le_right s t).trans ht',?_⟩
  intro l α r ha hv hm hr he
  obtain ⟨hsim,hphys,im,hu,_,rates⟩ := data l α r ha hv hm hr (le_trans he (min_le_right _ _))
  refine ⟨hsim,hphys,im,hu,?_⟩
  intro D d hD hd
  obtain ⟨a,C,ha',hC,est⟩ := hsharp l α r ha hv hm hr (le_trans he (min_le_left _ _)) D d hD hd
  obtain ⟨b,hb,examples⟩ := (rates D d hD hd).2
  have hl : 1 ≤ l := by exact_mod_cast (by linarith : (1:ℝ) ≤ l)
  have reg := regular_inclusion hl (show smallClass l α r ⊆ regular l α r from small_regular)
  refine ⟨a,C,b,ha',hC,hb,?_⟩
  filter_upwards [est,examples,eventually_ge_atTop (2:ℝ)] with K up low hk
  refine ⟨hk,?_⟩
  intro δ hδ hδ'
  have pos : 0 < K := by linarith
  obtain ⟨x,y⟩ := low δ hδ hδ'
  exact ⟨independent_sample hphys reg unique pos distance_two x,
    independent_sample hphys reg unique pos distance_top y,up δ hδ hδ'⟩

#print axioms common_threshold
end Helmholtz.Main.WindowAudit
end
