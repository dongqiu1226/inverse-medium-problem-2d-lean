import NextA3Centre
import NextA3Score
import NextA2Physical

/-! Keep the error estimate attached to each full operator while choosing
a common long-tail sequence. The band cap comes from the physical diagonal,
so it is independent of the cost of the three-wave estimate. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late
open Set Filter MeasureTheory LongChain Elliptic
open scoped Real Topology
open Helmholtz.Data (Medium)
open Helmholtz.HourD (Operators)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (annulus_data)

attribute [local instance] Arc.Plan.indexMetric

variable {S : Set Medium} {G U : Set Arc.Coeff} {c u τ T a b S₀ K k₀ d : ℝ}
    {χ : ℝ → ℝ} {M N : ℕ} {μ : Measure Plane} [IsProbabilityMeasure μ]
    {D : Operators}

theorem physical_cap (ha : 0 < a) (hb : a ≤ b)
    (hband : Arc.PhysicalBand D μ S U S₀ K k₀ d a b) : RowCap S D 1 2 := by
  obtain ⟨C,hC⟩ := hband
  obtain ⟨t,ht,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hC
  refine diagonal_band (δ:=1) (μ:=μ) (G:=U) (L:=S₀) (K:=K) (k:=k₀) (d:=d)
    ht (abs_nonneg C) ha hb ?_ zero_lt_one
  intro p h hp hs
  exact hh ⟨hp,hs⟩ _ (le_abs_self C) p.val p.property.1 p.property.2.1

variable (p : Arc.Plan S G μ c u 2 τ T (strongRequirement T c u) χ M N)

def inverseAt (i : Subtype (nearClass S p.δ)) (h : ℝ) :=
  p.inv.V (Arc.leftAt μ i h) (Arc.rightAt μ i h) h

def pairAt (i : Subtype (nearClass S p.δ)) (h _C : ℝ) :=
  Arc.EligiblePair (Arc.leftAt μ i h) (Arc.rightAt μ i h) (c/2) (2*u) (2*u) p.η

def step (D : Operators) (a b : ℝ) (j : Fin M) (i : Subtype (nearClass S p.δ))
    (h C : ℝ) (k : ℕ) :=
  GoodAt p.T p.P (inverseAt p i h) N (Score D a b i h) (pairAt p i h)
    (p.gauge j) 2 (p.gap j) h C k

def Passage (D : Operators) (a b : ℝ) :=
  ∀ j : Fin M, ∀ σ : ℝ → p.At j, ∃ c : ℝ, ∀ k : ℕ,
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ C ≥ c, step p D a b j (p.chooseAt σ h) h C k

theorem collected (ha : 0 < a) (hb : a < b) (hroute : Passage p D a b)
    (hband : Arc.PhysicalBand D μ S U S₀ K k₀ d a b) :
    RowCap S D 1 2 ∧ RawBlock S D := by
  refine ⟨physical_cap ha hb.le hband,?_⟩
  obtain ⟨Z⟩ := p.graph
  have along : Along p.code p.gauge p.gap 2 p.T p.P (inverseAt p) N
      (Score D a b) (pairAt p) :=
    Arc.split_indices p.code (step p D a b) hroute
  obtain ⟨C,h₀,W,L,hC,hh₀,_,hl,hx,sl,hsl⟩ := choose_family Z along
  have hv := p.inv.rapid (I:=Subtype (nearClass S p.δ)) (m:=Arc.leftAt μ) (n:=Arc.rightAt μ) hh₀ hx
  obtain ⟨h₁,h₂,h₃⟩ := annulus_data p.r_pos p.pad
  refine from_patches (V:=inverseAt p) (W:=W) (U:=L)
    p.code Z.space Z.compact Z.w Z.continuous (by norm_num : (0:ℝ)<1/2)
    Z.bounds Z.rise p.output Arc.shell_ok h₁ h₂ h₃ p.input p.index.near ha hb hC hh₀ ?_ hl hv
  exact fun i h hh hs => ⟨sl i h hh hs,hsl i h hh hs⟩

end Helmholtz.Nontrapping.ShellGain.Late
end
