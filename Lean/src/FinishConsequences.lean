import FinishCrossBlock
import FinishCrossBothCosts
import WFB3FinishModulus
import WFC3FinishAllScales

/-! Manuscript-facing forms of the three theorems and the corollary.
The same map F and the same pair used for detection remain visible.
No data regularity or extra uniqueness assumption is required. -/
noncomputable section
namespace Helmholtz.Main
open Set Filter OpticalAudit
open scoped Topology ContDiff
open Helmholtz.Data Helmholtz.HourD
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Critical Helmholtz.Critical.WFC0
open Helmholtz.Simple (psi2 psiInf)
open Helmholtz.P1S5Flow (smallClass)
open Helmholtz2D.Radius (radius)
set_option maxHeartbeats 3200000

structure SectionOne (F : Forward) : Prop where
  results : Paper F
  nontrapping : UniformNontrapping
  physical_priors : PhysicalStability
  physical_blocks : PhysicalBlocks
  simple_costs : IndependentCosts
  sharp : SharpObservations F
  optimality : ∀ (l : ℕ) (β : ℝ), 0 < β → β ≤ 1 → 5 ≤ (l:ℝ)+β →
    let m := (l:ℝ)+β
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε ≤ η →
      let S := smallClass l β ε
      ForwardProblem S F ∧ ∀ D d : ℝ, 0 < D → 0 < d →
        ∃ c U c₀ V : ℝ, 0 < c ∧ 0 < U ∧ 0 < c₀ ∧ 0 < V ∧
          ∀ᶠ K : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ K^(-d) →
            ∀ G : Forward, ForwardProblem S G →
            ExactModuli S G energyError K δ D c U c₀ V
              (psi2 m K δ (radius K δ)) (psi2 m K δ K) ∧
            ExactModuli S G uniformError K δ D c U c₀ V
              (psiInf m K δ (radius K δ)) (psiInf m K δ K)
  instability : ∀ ε : ℝ, 0 < ε → PhysicalInstability ε F
  fixed : ∀ ε p θ : ℝ, 0 < ε → 0 < p → 0 < θ →
    ∃ (n₀ : Medium) (x : ℝ → Pair ε), Focal ε n₀ ∧
      (∀ K, Focal ε (x K).val.1 ∧ Focal ε (x K).val.2) ∧ UniformJets x n₀ ∧
      (∀ j, Tendsto (fun K => max (cj j (x K).val.1 n₀) (cj j (x K).val.2 n₀))
        atTop (𝓝 0)) ∧
      ForwardProblem (family x) F ∧
      ∀ G : Forward, ForwardProblem (family x) G → ∀ β : ℝ, 0 < β → β < 1 →
        Tendsto (fun K : ℝ => gap (x K) /
          (maximum (err G (x K)) (Icc (K^β) K) ^ θ + K^(-p))) atTop atTop

theorem Paper.section_one {F : Forward} {H : Radial.Profile} (P : Paper F)
    (facts : ClassicalFacts H) (o : CoreOptics) : SectionOne F := by
  refine ⟨P,P.uniform_nontrapping,P.physical_nontrapping,P.physical_blocks facts,
    P.independent_costs facts,P.sharp_observations facts,fun _ _ hb hv hm => P.optimality facts hb hv hm,
    fun _ he => P.all_scales facts o he,?_⟩
  intro ε p θ he hp ht
  obtain ⟨n₀,x,h₀,hc,tail⟩ := P.fixed_background he hp ht
  exact ⟨n₀,x,focal o h₀,fun K => ⟨focal o (x K).property.1,focal o (x K).property.2⟩,
    uniform_jets h₀.1.1 hc,hc,tail⟩

#print axioms Paper.section_one
end Helmholtz.Main
end
