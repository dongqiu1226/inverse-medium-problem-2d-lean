import FinishCrossMain
import FinishCrossSharpOptimal

/-! Class C. Theorem 1.2, main.tex 254–277. On the entire simple
family, combine the two upper bounds with representatives selected
separately on the two singleton media. In the sharp regime the
full-band witnesses are chosen before either measurement. -/
noncomputable section
namespace Helmholtz.Main
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Helmholtz.Data Helmholtz.HourD
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Simple (psi2 psiInf)
open Helmholtz.Simple.Diff (regular small_regular)
open Helmholtz.Simple.Diff.Regularization (SimpleLimits differentiableMedia regular_inclusion)
open Helmholtz.P1S5Flow (smallClass smallClass_distinct)
open Helmholtz2D.Radius (radius radius_ge)
set_option maxHeartbeats 2600000

variable {F : Forward} {Y : Radial.Profile}

def IndependentCosts :=
  ∀ (l : ℕ) (β : ℝ), 0 < β → β ≤ 1 → 5 ≤ (l:ℝ)+β →
    let m := (l:ℝ)+β
    ∀ S : Set Medium, (∃ M : ℝ, 0 ≤ M ∧ S ⊆ regular l β M) → SimpleLimits S →
      ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ, 2 ≤ K → ∀ u ∈ S, ∀ v ∈ S, ∀ G H : Forward,
        ForwardProblem {u} G → ForwardProblem {v} H →
        let e := observedError G H u v
        IntegrableOn e (Data.band K) ∧
        (∀ k ∈ Data.band K,
          energyError u v ≤ C * psi2 m K (e k) K ∧
          uniformError u v ≤ C * psiInf m K (e k) K) ∧
        (∀ δ : ℝ, 0 < δ → Data.mean e K ≤ δ →
          energyError u v ≤ C * psi2 m K δ (radius K δ) ∧
          uniformError u v ≤ C * psiInf m K δ (radius K δ)) ∧
        (Data.mean e K = 0 → u = v)

theorem Paper.independent_costs (P : Paper F) (facts : ClassicalFacts Y) :
    IndependentCosts := by
  dsimp only [IndependentCosts]
  intro l β hb hv hm S hS hs
  obtain ⟨M,hM,h⟩ := hS
  obtain ⟨⟨C,hC,est⟩,uniq,_⟩ := (P.simple l β hb hv hm).1 S M hM h hs
  have hl : 1 ≤ l := by exact_mod_cast (by linarith : (1:ℝ) ≤ (l:ℝ))
  have hd := regular_inclusion hl h
  refine ⟨C,hC,?_⟩
  intro K hK u hu v hv' G H g t
  have hi : (0:ℝ) < K := by linarith
  have eq (k) (hk : k ∈ Data.band K) :
      mismatch F u v k = observedError G H u v k :=
    P.compare_readings (hd hu) (hd hv') g (mem_singleton u) t (mem_singleton v)
      ((half_pos hi).trans_le hk.1)
  have av : Data.mean (mismatch F u v) K = Data.mean (observedError G H u v) K := by
    unfold Data.mean
    apply congrArg (2/K * ·)
    exact setIntegral_congr_fun measurableSet_Icc eq
  have ha := forward_continuous facts g (mem_singleton u) (hd hu)
  have hb' := forward_continuous facts t (mem_singleton v) (hd hv')
  have hc : ContinuousOn (observedError G H u v) (Data.band K) :=
    (ha.sub hb').norm.mono (fun _ hk => (half_pos hi).trans_le hk.1)
  obtain ⟨one,avg⟩ := est K hK u hu v hv'
  refine ⟨hc.integrableOn_compact isCompact_Icc,?_,?_,?_⟩
  · intro k hk
    rw [← eq k hk]
    exact one k hk
  · intro δ hp hδ
    exact avg δ hp (av.trans_le hδ)
  intro hzero
  exact uniq K hK u hu v hv' (av.trans hzero).le

/-- Common threshold and constants for the two exact moduli and their
actual witnesses. No compactness of the set of medium pairs is used. -/
def SharpObservations (F : Forward) :=
  ∀ (l : ℕ) (β : ℝ), 0 < β → β ≤ 1 → 5 ≤ (l:ℝ)+β →
    let m := (l:ℝ)+β
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε ≤ η →
      let S := smallClass l β ε
      ForwardProblem S F ∧ ∀ D d : ℝ, 0 < D → 0 < d →
        ∃ c U c₀ V : ℝ, 0 < c ∧ 0 < U ∧ 0 < c₀ ∧ 0 < V ∧
          ∀ᶠ K : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ K^(-d) →
            OptimalPair S energyError K δ D (c/2) (c₀/2)
              (psi2 m K δ (radius K δ)) (psi2 m K δ K) ∧
            OptimalPair S uniformError K δ D (c/2) (c₀/2)
              (psiInf m K δ (radius K δ)) (psiInf m K δ K) ∧
            ∀ G : Forward, ForwardProblem S G →
              ExactModuli S G energyError K δ D c U c₀ V
                (psi2 m K δ (radius K δ)) (psi2 m K δ K) ∧
              ExactModuli S G uniformError K δ D c U c₀ V
                (psiInf m K δ (radius K δ)) (psiInf m K δ K)

theorem Paper.sharp_observations (P : Paper F) (facts : ClassicalFacts Y) :
    SharpObservations F := by
  dsimp only [SharpObservations]
  intro l β hb hv hm
  have hl : 1 ≤ l := by exact_mod_cast (by linarith : (1:ℝ) ≤ (l:ℝ))
  obtain ⟨η,hη,h⟩ := P.optimality facts hb hv hm
  refine ⟨η,hη,?_⟩
  intro ε he hε
  have hi := regular_inclusion hl (small_regular (l:=l) (β:=β) (ε:=ε))
  obtain ⟨a,ha,_⟩ := smallClass_distinct hm hb hv he
  obtain ⟨f,hf⟩ := h ε he hε
  refine ⟨f,?_⟩
  intro D d hD hd
  obtain ⟨c,U,c₀,V,hc,hU,hc₀,hV,est⟩ := hf D d hD hd
  refine ⟨c,U,c₀,V,hc,hU,hc₀,hV,?_⟩
  filter_upwards [est,eventually_gt_atTop (0:ℝ)] with K hK hk
  intro δ hδ hsmall
  obtain ⟨h₂,hInf⟩ := hK δ hδ hsmall F f
  have hq := hk.trans_le (radius_ge hk hδ)
  exact ⟨h₂.pair P facts hi ⟨a,ha⟩ (by simp [energyError]) hk hδ hc (by unfold psi2; positivity),
    hInf.pair P facts hi ⟨a,ha⟩ (by simp [uniformError]) hk hδ hc (by unfold psiInf; positivity),
    hK δ hδ hsmall⟩

#print axioms Paper.independent_costs
#print axioms Paper.sharp_observations
end Helmholtz.Main
end
