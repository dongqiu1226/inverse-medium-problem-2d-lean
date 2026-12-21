import NextA2Reference
import NextA3Measured

/-! Fix the output partitions and multiplier for all the reference
centres. The support width is a lower bound over the centres, not over
the unknown coefficient pairs. The parametrix does not depend on
which centre will be used to estimate the long branch. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc
open Set MeasureTheory Filter LongChain
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
  (SumAnnulus complexSymbol annulus_data)
open Helmholtz.Concentration.Virial (C1Close)
open Helmholtz.Data (Medium)
open Helmholtz.ShortSymbol (Symbol)
open scoped Topology ContDiff

variable {S : Set Medium} {G : Set Coeff} {a D A ρ τ t : ℝ} {χ : ℝ → ℝ}
  {μ : Measure Plane} [IsProbabilityMeasure μ] {R : Requirement} {M N : ℕ}

structure Plan (S : Set Medium) (G : Set Coeff) (μ : Measure Plane)
    (a D ρ τ t : ℝ) (R : Requirement) (χ : ℝ → ℝ) (M N : ℕ) where
  z : Centres G ρ τ t R M
  B : Fin N → Symbol
  s : ℝ
  s_pos : 0 < s
  s_le : ∀ i, s ≤ (z.item i).size
  cover : Incoming B s
  r : ℝ
  u : ℝ
  r_pos : 0 < r
  range : r ≤ u
  r_le : ∀ i, r ≤ (z.item i).d/2
  u_ge : ∀ i, 4*(z.item i).d⁻¹+(z.item i).d ≤ u
  φ : Plane → ℝ
  T : ℝ → Op
  P : ℝ → Op
  pad : SumAnnulus r u φ
  output : SymbolOf T target
  input : SymbolOf P (complexSymbol φ)
  norm : ∀ h, ‖P h‖ ≤ 1
  η : ℝ
  C : ℝ
  h₀ : ℝ
  δ : ℝ
  η_pos : 0 < η
  C_pos : 0 < C
  inv : Prepared T P B χ (a/2) (2*D) (2*D) η C
  index : Assignment S μ a D η δ h₀ z.w (fun i => (z.item i).radius)

theorem plan (H : Cohort S G a D A) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1)
    (hχ : BandLight χ (a/2) (2*D))
    (hc : ∀ m ∈ G, Nonempty (Reference ρ τ t R m)) :
    ∃ M N : ℕ, Nonempty (Plan S G μ a D ρ τ t R χ M N) := by
  obtain ⟨M,⟨z⟩⟩ := H.select hc
  obtain ⟨s,hs,hs'⟩ := common_small (fun i => (z.item i).size)
    (fun i => (z.item i).win.small)
  obtain ⟨N,B,hB⟩ := incoming hs
  obtain ⟨r,hr,hr'⟩ := common_small (fun i => (z.item i).d/2)
    (fun i => half_pos (z.item i).win.radius)
  obtain ⟨u,_,hu⟩ := common_large (fun i => 4*(z.item i).d⁻¹ + (z.item i).d)
  obtain ⟨φ,P,hφ,hP,hn⟩ := Late.pad_operator hr (le_max_left r u)
  obtain ⟨T,hT,_⟩ := target_multiplier
  obtain ⟨hc₁,hc₂,_⟩ := annulus_data hr hφ
  obtain ⟨η,C,hη,hC,⟨hp⟩⟩ := prepare (L := 2*D) hB hχ (half_pos H.lower)
    (by linarith [H.upper,H.lower]) (by linarith [H.cap]) hc₁ hc₂ hT hP
  obtain ⟨δ,h₀,⟨hi⟩⟩ := assignment H hμ hη (w:=z.w) (r:=fun i => (z.item i).radius)
    (fun i => (z.item i).small) z.cover
  exact ⟨M,N,⟨⟨z,B,s,hs,hs',hB,r,max r u,hr,le_max_left _ _,hr',
    fun i => (hu i).trans (le_max_right _ _),φ,T,P,hφ,hT,hP,hn,η,C,h₀,δ,hη,hC,hp,hi⟩⟩⟩

namespace Plan
variable (p : Plan S G μ a D ρ τ t R χ M N)

def gauge (j : Fin M) := (p.z.item j).gauge
def gap (j : Fin M) := (p.z.item j).gap
def code := p.index.code

local instance indexMetric (k : ℕ) : MetricSpace (Fin k) :=
  TopologicalSpace.metrizableSpaceMetric _

theorem graph : Nonempty (Late.Graph p.gauge p.gap ρ) :=
  Late.make_graph (fun j => (p.z.item j).cont) (fun j => (p.z.item j).win.gap) ρ

theorem window (j : Fin M) :
    Late.Window (p.z.w j) (p.gauge j) seedSet ρ τ t (p.z.item j).d (p.gap j) p.s :=
  (p.z.item j).win.shrink p.s_pos (p.s_le j)

def At (j : Fin M) := {i : Subtype (nearClass S p.δ) // p.code i = j}

def chooseAt {j : Fin M} (σ : ℝ → p.At j) (h : ℝ) := (σ h).val

theorem nearby {j : Fin M} (σ : ℝ → p.At j) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      let i := p.chooseAt σ h
      EligiblePair (leftAt μ i h) (rightAt μ i h) (a/2) (2*D) (2*D) p.η ∧
      C1Close (leftAt μ i h) (p.z.w j) (p.z.item j).radius ∧
      C1Close (rightAt μ i h) (p.z.w j) (p.z.item j).radius := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds p.index.scale)] with h hh ht
  have h₀ : h ≤ p.h₀ := (show h < p.h₀ from ht).le
  let i := p.chooseAt σ h
  have he : p.index.code i = j := (σ h).property
  have hc := p.index.nearby i h hh h₀
  rw [he] at hc
  exact ⟨p.index.pair i h hh h₀,hc⟩

end Plan

/-- Finite disjunction and eventual bounds. Extend each selected
subsequence by a fixed element in its own fibre. Empty fibres need
neither an arbitrary element nor a nontrivial estimate. -/
theorem split_indices {I : Type} (code : I → Fin M)
    (goal : Fin M → I → ℝ → ℝ → ℕ → Prop)
    (hg : ∀ j, ∀ σ : ℝ → {i : I // code i = j}, ∃ c : ℝ, ∀ k : ℕ,
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ C : ℝ, c ≤ C → goal j (σ h).val h C k)
    (σ : ℝ → I) :
    ∃ c : ℝ, ∀ k : ℕ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ C : ℝ, c ≤ C →
      goal (code (σ h)) (σ h) h C k := by
  classical
  have ex (j : Fin M) : ∃ c : ℝ, ∀ k : ℕ, ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ C : ℝ, c ≤ C → code (σ h) = j → goal j (σ h) h C k := by
    by_cases hj : ∃ i, code i = j
    · obtain ⟨i,hi⟩ := hj
      let f : ℝ → {i : I // code i = j} := fun h =>
        if t : code (σ h) = j then ⟨σ h,t⟩ else ⟨i,hi⟩
      obtain ⟨c,hc⟩ := hg j f
      refine ⟨c,?_⟩
      intro k
      filter_upwards [hc k] with h hz C hC he
      simpa only [f,dif_pos he] using hz C hC
    exact ⟨0,fun k => Eventually.of_forall fun h C _ he => (hj ⟨σ h,he⟩).elim⟩
  choose c hc using ex
  obtain ⟨b,_,hb⟩ := common_large c
  refine ⟨b,?_⟩
  intro k
  filter_upwards [eventually_all.mpr (fun j => hc j k)] with h hh C hC
  exact hh _ C ((hb _).trans hC) rfl

end Helmholtz.Nontrapping.ShellGain.Arc
end
