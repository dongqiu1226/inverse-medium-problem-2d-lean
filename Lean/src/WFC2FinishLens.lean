import WFC1FinishPropagation
import WFC1FinishProducts
import NextD1Critical
import WFC1FinishSphere
import WFC1FinishRules

/-! main.tex, Lemmas 6.2 and 6.3. A single family of disk inverses
is constructed before choosing the lens, its multiplicity, the Taylor
order or the polynomial frequency window. The logarithmic derivative
estimate has no upper frequency restriction. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct Real Topology
namespace Helmholtz.Instability.P1HS.Cone
open P1Flow P1Flow.Emission P1Flow.Cutoff P1Flow.Model TestSpace Strip
open Helmholtz.HourD
open Helmholtz.Instability.Patch.WFC1
open WFC1 WFC1.RigidStrip
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 2048

variable {A : Op ℂ LocalOp} {B : ℂ → ℂ} (lee : LeeFlow (Phase ℂ))
    {e : OrthonormalBasis (Fin 2) ℝ ℂ} {P D : CompOp ℂ LocalOp}
    {H : Radial.Profile} {ν : Measure Triple}
    {ι : Type} [Countable ι] (basis : HilbertBasis ι ℂ (Waves arc))

def LogarithmicBound (basis : HilbertBasis ι ℂ (Waves arc))
    (F : ℝ → DiskOp) (M : Model ℂ) :=
  ∀ kMin : ℝ, ∀ m : ℕ, ∃ (L : ℕ) (C N₀ : ℝ), 0 < C ∧ 1 ≤ N₀ ∧
    ∀ N : ℝ, N₀ ≤ N → ∀ k : ℝ, max 1 kMin ≤ k → ∀ b : ℝ, |b| ≤ (N^3)⁻¹ →
    let V := iteratedDeriv m (commonGenerator basis M F N k) b
    let S := commonScatter M F N k
    ‖V‖ ≤ C * k^(3/2 : ℝ) * N^L ∧
    includeHS basis V = iteratedDeriv m ((fun u => star (S u)) * deriv S) b ∧
    includeHS basis V = iteratedDeriv m (fieldGenerator M F N k) b

include lee in
theorem lens_estimates (w : WeylBounds e A P D) (weyl : SchwartzDisk.Realization A P D)
    (hB : Hankel.Outgoing B) (c : ClassicalFacts H)
    (hj : BesselNormalization H) (ex : Source.ExteriorExpansion) (hs : Source.SameHankel B H)
    (ck : Source.CompactKernel) (gps : Source.PlaneEstimate)
    (pde : PhysicalPropagation.InteriorTheory) (loc : Localization A) (ps : Pseudolocal A)
    (i : InteriorRegularity) (g : GreenTesting) (disk : OffWindow.DiskEstimates A)
    (law : Surface.AreaFormula ν) (harm : Surface.HarmonicBasis ν)
    (cal : Surface.StandardChart harm.chart) :
    ∃ F : ℝ → DiskOp,
      (∀ k : ℝ, 1 ≤ k → Represents area (F k) (radial coordinates k⁻¹ (Source.fill B)) ∧
        GPSDirect k⁻¹ (F k) ∧ FreeSourceLaw k (F k)) ∧
      ∀ (r p : ℕ) (h : LensData r p),
        OddVariationsGoal r (commonScatter (diskModel h.model) F)
          (includeHS (Y:=Waves arc) basis) ∧
        LogarithmicBound basis F (diskModel h.model) := by
  have pr := pde.principle loc lee
  have pairing := weyl.uncut
  have rules := weyl.products
  have sr := disk.standard loc
  obtain ⟨wl,rt⟩ := Surface.complete_round w.sequences.2.2 pairing pr loc ps i g sr law
    harm.spectral cal
  have hb := Source.fill_same hs
  have hf := Source.fundamental c hb
  have hn := Source.normal_fill hs hj
  have hx := Source.outgoing_fill hB
  obtain ⟨F,hF⟩ := Source.family ck c hb (Source.monotone_volume c hb gps)
  have hw : ∀ K : Mask ℂ, Realizes volume (density nearDiagonal) K → WeylTest coordinates K A :=
    fun _ hm => masked_of_uncut pairing hm
  have opt : Optics F A lee (Source.fill B) :=
    ⟨hw,w.sequences.2.2,pr,loc,ps,hx,hn,hf,hF,i,g,disk_gradient⟩
  refine ⟨F,fun k hk => ⟨(hF k hk).1,(hF k hk).2,
    Source.law c ex hb (zero_lt_one.trans_le hk) (hF k hk).1⟩,?_⟩
  intro r p h
  constructor
  · obtain ⟨δ,m⟩ := margin_exists h
    have step : ProjectionSteps A (Source.fill B) lee harm.chart :=
      projections sr wl rt (pairing_of_uncut pairing)
    have inputs := projected_inputs opt step m
    have paths := WFC1.strip_of_inputs h F A (select δ) harm.chart lee
      (fun k hk => (hF k hk).2) inputs
    have pieces := WFC1.chart_from_realization h F A (select δ) harm.chart lee paths
    have window := WFC1.window_of_chart h F A (select δ) harm.chart
      (fun k hk => (hF k hk).2) pieces
    exact WFC1.odd_on_disk basis h F A (select δ) hf hF window
  obtain ⟨hp,hd⟩ := pairing.model rules
  intro kMin m
  exact lens_generator basis lee h w hw hp hd hx hn hf hF kMin m

#print axioms lens_estimates
end Helmholtz.Instability.P1HS.Cone
end
