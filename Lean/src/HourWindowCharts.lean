import HourAClosure
import HourPairedWindows

/- The two regularity branches use the same near-pair indexing
but consume different comparison estimates. In the Sobolev branch
the pointwise upper bound follows from the medium constraints. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Elliptic
open MeasureTheory Set LongChain Causal
open Helmholtz.HourD Helmholtz.Main
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.Data (Medium Forward)
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Nontrapping.PhysicalPrior (C11 Sobolev)
open Helmholtz.Concentration.Virial (Coefficient)
open scoped Real

variable {κ : Type*} [PseudoMetricSpace κ] {N : ℕ}
    {S : Set Medium} {D : Operators} {H : Radial.Profile} {F : Forward}
    {G : Set (Plane → ℝ)} {a b L d δ C A k₀ K₀ α M : ℝ}
    {lo hi J h₀ K P B R U ε τ G₀ : ℝ}
    {μ : Measure Plane} [IsProbabilityMeasure μ]
    {u : Shape} {f : FilterChoice (turn*ε)} {Ω : Set Plane}

theorem charts_h52 (hk : 0 < k₀) (hK : k₀ < K₀) (hα : 0 < α) (hα' : α < 1)
    (ha : 0 < a) (hb : ∀ x ∈ S, ∀ z, a ≤ x.n z ∧ x.n z ≤ b)
    (hM : 0 ≤ M) (hp : ∀ x ∈ S, Sobolev (5/2) M x) (hn : Escapes S)
    (o : OpticalFacts) (c : ClassicalFacts H) (hf : ForwardProblem S F)
    (grad : PoissonGradient G₀) (hg : 0 ≤ G₀) (hd : 0 < d) (hL : 3/2 < L)
    (hc : PhysicalCuts D G L) (he : ∀ m ∈ G, Eligible d m) (hS : media S ⊆ G)
    (X : Charts κ N S δ lo hi J h₀) (e : X.Bands D μ G L K k₀ d C)
    (hK' : 0 ≤ K) (hc' : 0 ≤ C) (hP : 0 ≤ P) (hB : 0 ≤ B)
    (hA : 0 ≤ A) (hs : SplitCost A)
    (hJ : measuredCost P lo hi B (2*replCost A K hi C (3*M)) ≤ J)
    (r : X.Readings D μ P B) :
    WindowConclusion S F k₀ K₀ α (5/2) (3/4) (3/2) := by
  have hu (x : Medium) (hx : x ∈ S) (z : Plane) : |x.n z| ≤ b := by
    rw [abs_of_pos (ha.trans_le (hb x hx z).1)]
    exact (hb x hx z).2
  obtain ⟨cap,raw⟩ := X.sobolev c e hK' hc' hP hB hM hp hu hA hs hJ r
  exact raw_h52 hk hK hα hα' ha hb hM hp hn o c hf grad hg hd hL hc he hS cap raw

theorem charts_c11 (hk : 0 < k₀) (hK : k₀ < K₀) (hα : 0 < α) (hα' : α < 1)
    (ha : 0 < a) (hb : ∀ x ∈ S, ∀ z, a ≤ x.n z ∧ x.n z ≤ b)
    (hM : 0 ≤ M) (hp : ∀ x ∈ S, C11 M x) (hn : Escapes S)
    (o : OpticalFacts) (c : ClassicalFacts H) (hf : ForwardProblem S F)
    (grad : PoissonGradient G₀) (hg : 0 ≤ G₀) (hd : 0 < d) (hL : 3/2 < L)
    (hc : PhysicalCuts D G L) (he : ∀ m ∈ G, Eligible d m) (hS : media S ⊆ G)
    (X : Charts κ N S δ lo hi J h₀) (e : X.Bands D μ G L K k₀ d C)
    (hε : 0 < ε) (hA : 0 ≤ A) (hcompat : u.Compatible (turn*ε) f) (hΩ : IsCompact Ω)
    (hc' : 1 ≤ C) (hK' : K*hi ≤ C) (hB : 0 ≤ B) (hP : 0 ≤ P)
    (ht : ∀ h, 0 < h → h < h₀ → Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.radius h ≤ 1/2)
    (hx : ∀ x ∈ S, Coefficient x.n U)
    (hfc : f.cost U ≤ C) (hraw : rawCost U ≤ A) (hε' : (turn*ε)^(-1/4:ℝ) ≤ C)
    (hJ : correctedCost P lo hi B C τ A Ω ≤ J)
    (r : X.Readings D μ P B)
    (left : ∀ (i : Subtype (nearClass S δ)) h hh hs j,
      Arm D μ u f false i.val.1.n i.val.2.n τ h A C Ω (r i h hh hs j).χ (r i h hh hs j).M)
    (right : ∀ (i : Subtype (nearClass S δ)) h hh hs j,
      Arm D μ u f true i.val.2.n i.val.1.n τ h A C Ω (r i h hh hs j).χ (r i h hh hs j).M) :
    WindowConclusion S F k₀ K₀ α 2 (4/5) 2 := by
  obtain ⟨cap,raw⟩ := X.lipschitz c e hε hA hcompat hΩ hc' hK' hB hP ht hx hfc
    hraw hε' hJ r left right
  exact raw_c11 hk hK hα hα' ha hb hM hp hn o c hf grad hg hd hL hc he hS cap raw

end Helmholtz.Nontrapping.ShellGain.Elliptic
end
