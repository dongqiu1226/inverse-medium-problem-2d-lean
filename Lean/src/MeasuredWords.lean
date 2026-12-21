import LongProducts
import FinishDLongGraph

/-! Use one code for the actual measured long branches of the near pair.
The annular multiplier is fixed before the decay order or the scales.
All inner scales in (0,h] are allowed, including scales chosen from
earlier steps. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late
open Set Filter MeasureTheory LongChain
open scoped Topology Classical
attribute [local instance] Helmholtz.Nontrapping.ShellGain.Arc.Plan.indexMetric
open Helmholtz.Data (Medium)
open Helmholtz.HourD (Operators)
open Helmholtz.Nontrapping.EscapeGraph.Words (indexed run)

variable {S : Set Medium} {G : Set Arc.Coeff} {c u τ T a b S₀ C γ : ℝ}
    {χ «ω» α : ℝ → ℝ} {M N : ℕ} {μ : Measure Plane} [IsProbabilityMeasure μ]
    {D : Operators} {l : Plane → ℝ}

theorem common_words
    (p : Arc.Plan S G μ c u 2 τ T (strongRequirement T c u) χ M N)
    (hC : 0 < C) (ordered : OrderedFamily p D S₀ a b «ω» α l γ C) :
    ∃ L : ℕ, 0 < L ∧ ∀ s : ℝ, 0 < s → ∃ K d : ℝ, 0 < K ∧ 0 < d ∧
      ∀ i : Subtype (nearClass S p.δ), ∀ h : ℝ, 0 < h → h < d →
        let A := selectedLong p D S₀ a b «ω» α l i
        (∀ t ∈ Ioc (0:ℝ) h, ∀ j : Fin N,
          ‖A t j‖ ≤ C ∧ ‖A t j - (A t j).comp (p.P t)‖ ≤ h^s) ∧
        ∀ t : ℕ → ℝ, (∀ j < L, t j ∈ Ioc (0:ℝ) h) →
          ∀ q : ℕ → Fin N, ∀ f : Signal,
            ‖run (fun j => A (t j) (q j)) f L‖ ≤ K*h^s*‖f‖ := by
  obtain ⟨orders,g,_,off⟩ := ordered
  obtain ⟨n,hn⟩ := exists_nat_gt (4*g.bound)
  have gap : g.bound - -g.bound < ((n+1:ℕ):ℝ)*(1/2) := by
    rw [Nat.cast_succ]
    linarith
  refine ⟨n+1,Nat.succ_pos _,?_⟩
  intro s hs
  obtain ⟨r,hr,H⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (orders s)
  obtain ⟨K,d,hK,hd,hprod⟩ :=
    indexed p.code (selectedLong p D S₀ a b «ω» α l) g.space g.compact g.w g.continuous (by norm_num : (0:ℝ) < 1/2)
      hC.le hr g.bounds gap g.rise (fun i t ht hu j => (H ⟨ht,hu⟩ i j).1) off s hs
  refine ⟨K,min r d,hK,lt_min hr hd,?_⟩
  intro i h hh hu
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hu
  refine ⟨?_,hprod i h hh h₂⟩
  intro t ht j
  have bound := H (show t ∈ Ioo (0:ℝ) r from ⟨ht.1,ht.2.trans_lt h₁⟩) i j
  exact ⟨bound.1,bound.2.2.trans (Real.rpow_le_rpow ht.1.le ht.2 hs.le)⟩

#print axioms common_words
end Helmholtz.Nontrapping.ShellGain.Late
end
