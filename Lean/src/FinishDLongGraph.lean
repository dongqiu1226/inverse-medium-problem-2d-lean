import FinishDLongFamily
import NextA3Graph

/-! Interface to the ordered iteration of §4.9. Choose two weights
once per medium pair and scale. The operators use the same weights
on every patch, at all real orders of decay. -/
noncomputable section
attribute [local instance] Helmholtz.Nontrapping.ShellGain.Arc.Plan.indexMetric
namespace Helmholtz.Nontrapping.ShellGain.Late
open Set Filter MeasureTheory LongChain
open scoped Topology Classical
open Helmholtz.Data (Medium)
open Helmholtz.HourD (Operators)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.EscapeGraph (IndexedOffGraph)

variable {S : Set Medium} {G : Set Arc.Coeff} {c u τ T a b S₀ C γ : ℝ}
    {χ ω α : ℝ → ℝ} {M N : ℕ} {μ : Measure Plane} [IsProbabilityMeasure μ]
    {D : Operators} {l : Plane → ℝ}

variable (p : Arc.Plan S G μ c u 2 τ T (strongRequirement T c u) χ M N)

def selectedLong (D : Operators) (S₀ a b : ℝ) (ω α : ℝ → ℝ) (l : Plane → ℝ)
    (i : Subtype (nearClass S p.δ)) (h : ℝ) (q : Fin N) : Op :=
  let m := Arc.leftAt μ i
  let n := Arc.rightAt μ i
  if e : Nonempty (Weights (m h)) ∧ Nonempty (Weights (n h)) then
    exactLongOp m n (p.B q) χ ω α l h
      (measuredOp D S₀ a b h χ l (p.B q) (Classical.choice e.1) (Classical.choice e.2))
  else 0

def RealOrders (D : Operators) (S₀ a b : ℝ) (ω α : ℝ → ℝ) (l : Plane → ℝ) (γ C : ℝ) :=
  ∀ s : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i : Subtype (nearClass S p.δ), ∀ q : Fin N,
    let A := selectedLong p D S₀ a b ω α l i h q
    ‖A‖ ≤ C ∧ RapidAt (p.gauge (p.code i)) 2 γ s h A ∧ ‖A - A.comp (p.P h)‖ ≤ h^s

theorem real_orders
    (H : ∀ k : ℕ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i,
      spectralStep p D S₀ a b ω α l γ (p.code i) i h C k) :
    RealOrders p D S₀ a b ω α l γ C := by
  intro s
  obtain ⟨k,hk⟩ := exists_nat_gt s
  filter_upwards [H k,small_schur] with h hh hs i q
  have hp : h^k ≤ h^s := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2.1 hk.le
  have e := And.intro (hh i).1 (hh i).2.1
  have hq := ((hh i).2.2 (Classical.choice e.1) (Classical.choice e.2) q).2
  simp only [selectedLong,dif_pos e]
  exact ⟨hq.bounded,⟨_,hq.action,hq.measurable,hq.support,
    fun x y hxy => (hq.ordered x y hxy).trans hp⟩,hq.annular.trans hp⟩

def OrderedFamily (D : Operators) (S₀ a b : ℝ) (ω α : ℝ → ℝ) (l : Plane → ℝ) (γ C : ℝ) :=
  RealOrders p D S₀ a b ω α l γ C ∧
    ∃ g : Graph p.gauge (fun _ => γ) 2,
      LongTail p.code g.space (selectedLong p D S₀ a b ω α l) 2 ∧
      IndexedOffGraph p.code g.space (selectedLong p D S₀ a b ω α l)

theorem ordered_family (hγ : 0 < γ)
    (H : ∀ k : ℕ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i,
      spectralStep p D S₀ a b ω α l γ (p.code i) i h C k) :
    OrderedFamily p D S₀ a b ω α l γ C := by
  have hs := real_orders p H
  obtain ⟨g⟩ := make_graph (F:=p.gauge) (γ:=fun _ => γ)
    (fun j => (p.z.item j).cont) (fun _ => hγ) 2
  have ht : LongTail p.code g.space (selectedLong p D S₀ a b ω α l) 2 := by
    intro δ hδ s _
    obtain ⟨d,hd,hq⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hs s)
    refine ⟨1,d,zero_lt_one,hd,?_⟩
    intro i h hh hu q
    obtain ⟨K,hK,hm,hz,hx⟩ := (hq ⟨hh,hu⟩ i q).2.1
    refine ⟨K,hK,hm,hz,?_⟩
    intro x y hsep
    rw [one_mul]
    by_cases hb : 2 < ‖x‖ ∨ 2 < ‖y‖
    · rw [hz x y hb,norm_zero]
      exact Real.rpow_nonneg hh.le _
    push_neg at hb
    apply hx x y
    by_contra! hxy
    have h₀ := hsep _ (g.incl (p.code i) x y hb.1 hb.2 hxy)
    rw [dist_self] at h₀
    exact hδ.not_ge h₀
  exact ⟨hs,g,ht,ht.graph⟩

end Helmholtz.Nontrapping.ShellGain.Late
end
