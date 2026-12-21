import FinishAMass
import FinishDMeasured
import TwoOrdersFromProfile
import PeanoGlobal

/-! Mixed a priori classes in Lemmas 4.5 and 4.7.
Select the physical experiment once. The diagonal of its two-medium
band bound suffices for the interior angular rows. The exterior field
uses the same operator family. No uniqueness identification between
separately chosen experiments is needed. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Measured
open Set Filter MeasureTheory LongChain Causal
open scoped Real Topology ContDiff
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Helmholtz.Data (Medium)
open Helmholtz.HourD (Operators OpticalFacts ClassicalFacts Escapes limits BesselNormalization)
open Helmholtz.Nontrapping.PhysicalPrior (C11 Sobolev)
open Helmholtz.Concentration.Virial (convergesC1)
open Helmholtz.Paper.WKB (TwoOrders)
open Helmholtz.Concentration.Shortening.Rounding.Evolution (SurfaceTheorem SignedCollar)
open Helmholtz.Concentration.Shortening.Rounding.Trace (SmoothComposition)
open Helmholtz.Concentration.Shortening.Rounding.Coarse.Peano (linearPeano)

variable {A : Set Medium} {G U : Set Arc.Coeff} {μ : Measure Plane} [IsProbabilityMeasure μ]
    {D : Operators} {Y : Radial.Profile} {Z : Set Phase} {l u J S K k₀ d M R : ℝ}

theorem disk_of_bands (E : Arc.Experiment A G U μ Y D l u J S K k₀ d) (ht : TwoOrders Y)
    (H : ∀ a b : ℝ, 0 < a → a ≤ b → Arc.PhysicalBand D μ A U S K k₀ d a b) :
    Arc.FullDiskRows D μ A := by
  intro a b ha hb
  obtain ⟨P,hP⟩ := H a b ha hb
  obtain ⟨B,L,_,hL,he⟩ := Main.Far.exterior_bound E.physics.classical ht E.physics.lower
    (show 2 ≤ S by linarith [E.size]) E.flight.floor E.physics.cuts E.physics.bounded
  have hs : ∀ᶠ h in 𝓝[>] (0:ℝ), L*h < a :=
    (show Continuous (fun h : ℝ => L*h) by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (show L*(0:ℝ)<a by simpa using ha))
  refine ⟨(max P B)^2+1,by positivity,?_⟩
  filter_upwards [hP,hs] with h hh hl k hk hk' n hn
  have pair := hh P le_rfl (n,n) hn hn
  have hp := pair.pos
  have hmem : k ∈ Icc (a/h) (b/h) := by
    rw [mem_Icc,div_le_iff₀ hp,le_div_iff₀ hp,mul_comm k]
    exact ⟨hk,hk'⟩
  have rows := pair.rows k hmem
  have hj := ((le_div_iff₀ hp).mpr hl.le).trans hmem.1
  have hpos := hL.trans_le hj
  exact ⟨Arc.total_mass pair.cuts pair.left hpos rows.original (he k hj _ pair.left),
    Arc.total_mass pair.cuts pair.first hpos rows.smooth (he k hj _ pair.first)⟩

theorem mixed_rows_measured (s : SurfaceTheorem) (t : SignedCollar) (p : SmoothComposition)
    (c : ClassicalFacts Y)
    (hj : BesselNormalization Y) (ac : Arc.Analytical Y)
    (hl : 0 < l) (hu : ∀ n ∈ A, ∀ x, l ≤ n.n x ∧ n.n x ≤ u) (he : Escapes A)
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hp : ∀ n ∈ A, Sobolev (5/2) R n ∨ C11 M n)
    (hk : IsCompact Z) (hz : ∀ z ∈ Z, z.2 ≠ 0) :
    ∃ (S : ℝ) (U : Set Arc.Coeff) (D : Operators) (V J K : ℝ),
      5 ≤ S ∧ (∀ z ∈ Z, ‖z.1‖+2 ≤ S) ∧
      Arc.Experiment A (limits A l u) U Arc.stencilLaw Y D l V J S K 1 (min l 1/2) ∧
      Arc.FullDiskRows D Arc.stencilLaw A ∧
      ∀ w : Arc.Coeff, ContDiff ℝ 1 w →
        (∃ v : ℕ → Medium, (∀ i, v i ∈ A) ∧ convergesC1 (fun i => (v i).n) w) →
        ∀ (a b : ℝ) (χ : ℝ → ℝ), Energy χ a b →
          UniformAt D Arc.stencilLaw A w Z χ S a b := by
  let o : OpticalFacts := (⟨linearPeano,s,t,p⟩ : Helmholtz.HourD.CoreOptics).expand
  obtain ⟨S,U,D,V,J,K,hS,hfit,E,hmeas⟩ :=
    lemma_4_7_physical o c hj ac hl hu he hM hR hp hk hz
  obtain ⟨_,W,hW⟩ := mixed_prior o hl hu hM hR hp
  have ht := Helmholtz.Main.HankelJets.orders_from_physics c ac
  exact ⟨S,U,D,V,J,K,hS,hfit,E,
    disk_of_bands E ht (fun _ _ ha hb => mixed_band E ha hb hR hW),hmeas⟩

#print axioms disk_of_bands
#print axioms mixed_rows_measured
end Helmholtz.Nontrapping.ShellGain.Measured
end
