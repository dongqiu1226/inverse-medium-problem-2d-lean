import GeWKBRegularForcing

/-!
Lemma 5.2, lines 1507–1514. Classification A/C.
Move a radial interval to the fixed compact unit segment. All
derivative bounds below are obtained from a compact neighborhood,
not from a global bound for the ray chart.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

open Helmholtz.Concentration.BTwo.Ge (NearC axis)

abbrev Parametric := Coordinates × ℝ → ℝ

def slab (r : ℝ) (q : Coordinates × ℝ) : Coordinates :=
  (r+(q.1.1-r)*q.2,q.1.2)

def sampled (F : Polar) (r : ℝ) : Parametric := fun q ↦
  (q.1.1-r) * Function.uncurry F (slab r q)

def closedUnit := Icc (0:ℝ) 1

def window (F : Parametric) := {q | NearC 1 F q}

theorem open_window (F : Parametric) : IsOpen (window F) := by
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  exact NearC.around hq

theorem compact_tube {F : Parametric} {p : Coordinates}
    (h : ∀ t ∈ closedUnit, NearC 1 F (p,t)) :
    ∃ a : ℝ, 0 < a ∧ closedBall p a ×ˢ closedUnit ⊆ window F := by
  have he : ({p} : Set Coordinates) ×ˢ closedUnit ⊆ window F := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    change x = p at hx
    subst x
    exact h t ht
  obtain ⟨u,v,hu,hv,h₀,h₁,h₂⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc (open_window F) he
  obtain ⟨a,ha,hab⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (h₀ (mem_singleton p)))
  refine ⟨a/2,by positivity,?_⟩
  exact (Set.prod_mono ((closedBall_subset_ball (by linarith : a/2 < a)).trans hab)
    h₁).trans h₂

variable {j : Polar} {s θ r : ℝ}

theorem Safe.segment (hrs : r ≤ s) (h : ∀ u ∈ Icc r s, Safe j u θ)
    (t : ℝ) (ht : t ∈ closedUnit) :
    NearC 1 (sampled (forcing j) r) ((s,θ),t) := by
  have h₀ : r+(s-r)*t ∈ Icc r s := by
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hrs) ht.1)
    · nlinarith [mul_nonneg (sub_nonneg.mpr hrs) (sub_nonneg.mpr ht.2)]
  have hf : NearC 1 (Function.uncurry (forcing j)) (slab r ((s,θ),t)) :=
    (h _ h₀).force
  have ht₀ : ContDiff ℝ 1 (slab r) := by unfold slab; fun_prop
  have ht₁ : ContDiff ℝ 1 (fun q : Coordinates × ℝ ↦ q.1.1-r) := by fun_prop
  filter_upwards [hf.comp (NearC.of_contDiff ht₀ ((s,θ),t))] with p hp
  exact ht₁.contDiffAt.mul hp

#print axioms open_window
#print axioms compact_tube
#print axioms Safe.segment
end Helmholtz.Paper.WKB
end
