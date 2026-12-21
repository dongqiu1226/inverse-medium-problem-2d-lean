import NextA2Plan
import NextA2Budget

/-! Join the finitely many local estimates without changing the scale
index of a coefficient pair. Separate the physical band estimate, which
is independent of the choice of escape function and of the decay order. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc
open Set MeasureTheory Filter LongChain Elliptic
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (annulus_data)
open Helmholtz.Data (Medium)
open Helmholtz.HourD (Operators ClassicalFacts)
open Helmholtz.Nontrapping.PhysicalPrior (Sobolev)
open scoped Topology ContDiff
attribute [local instance] Plan.indexMetric

variable {S : Set Medium} {G U : Set Coeff} {a b l u ρ τ t S₀ K k₀ d : ℝ}
  {χ : ℝ → ℝ} {μ : Measure Plane} [IsProbabilityMeasure μ]
  {R : Requirement} {M N : ℕ} {D : Operators}

def PhysicalBand (D : Operators) (μ : Measure Plane) (S : Set Medium)
    (U : Set Coeff) (S₀ K k₀ d a b : ℝ) :=
  ∃ c : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ C : ℝ, c ≤ C →
    ∀ p : MediumPair, p.1 ∈ S → p.2 ∈ S → PairBand D μ p U S₀ K k₀ d a b h C

namespace Plan
variable (p : Plan S G μ l u ρ τ t R χ M N)

def Step (D : Operators) (a b : ℝ) (j : Fin M) (i : Subtype (nearClass S p.δ))
    (h C : ℝ) (k : ℕ) :=
  ∃ A : Fin N → Op,
    Late.Observed p.B χ (leftAt μ i h) (rightAt μ i h) D μ i a b h C A ∧
    (∀ q, ‖A q‖ ≤ C) ∧ (∀ q, ‖A q-(A q).comp (p.P h)‖ ≤ C*h) ∧
    ∀ q, Late.RapidAt (p.gauge j) ρ (p.gap j) (k:ℝ) h (A q)

def Route (D : Operators) (a b : ℝ) :=
  ∀ j : Fin M, ∀ σ : ℝ → p.At j, ∃ c : ℝ, ∀ k : ℕ,
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ C : ℝ, c ≤ C → p.Step D a b j (p.chooseAt σ h) h C k

theorem collect (ha : 0 < a) (hb : a < b) (hroute : p.Route D a b)
    (hband : PhysicalBand D μ S U S₀ K k₀ d a b) :
    ∃ (C h₀ : ℝ) (X : Charts (Fin M) N S p.δ a b C h₀), 0 < C ∧ 0 < h₀ ∧
      X.Bands D μ U S₀ K k₀ d C ∧ Nonempty (X.Readings D μ C C) := by
  obtain ⟨Z⟩ := p.graph
  obtain ⟨h₁,h₂,h₃⟩ := annulus_data p.r_pos p.pad
  obtain ⟨c,hc⟩ := hband
  refine Late.measured_charts (code:=p.code) Z p.inv (leftAt μ) (rightAt μ)
    p.output shell_ok h₁ h₂ h₃ p.input p.index.near ha hb ?_
  intro σ
  obtain ⟨c',hc'⟩ := split_indices p.code (p.Step D a b) hroute σ
  refine ⟨max c c',?_⟩
  intro k
  filter_upwards [self_mem_nhdsWithin,hc,hc' k,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds p.index.scale)] with h hh hu hv ht C hC
  obtain ⟨hc₁,hc₂⟩ := max_le_iff.mp hC
  exact ⟨p.index.pair (σ h) h hh (show h < p.h₀ from ht).le,
    hu C hc₁ (σ h).val (σ h).property.1 (σ h).property.2.1,hv C hc₂⟩

theorem sobolev {H : Radial.Profile} {A W : ℝ}
    (ha : 0 < a) (hb : a < b) (hroute : p.Route D a b)
    (hband : PhysicalBand D μ S U S₀ K k₀ d a b)
    (c : ClassicalFacts H) (hk : 0 ≤ K) (hA : 0 ≤ A)
    (hreg : ∀ x ∈ S, Sobolev (5/2) A x) (hx : ∀ x ∈ S, ∀ z, |x.n z| ≤ W) :
    RowCap S D 1 2 ∧ RawBlock S D := by
  obtain ⟨C,h₀,X,hC,_,e,⟨r⟩⟩ := p.collect ha hb hroute hband
  exact X.sobolev_closed c e hk hC.le hC.le hC.le hA hreg hx r

end Plan
end Helmholtz.Nontrapping.ShellGain.Arc
end
