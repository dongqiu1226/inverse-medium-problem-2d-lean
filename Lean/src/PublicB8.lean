import JointPaperB8
import UnifiedObservations

/-! The public conclusion of UnifiedPaper using the hypotheses of JointPaperB8.
The free inverse is fixed before any choice of lens, order or frequency window. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct Real Topology
namespace Helmholtz.Instability.P1HS.Cone.Manuscript
open _root_.Helmholtz.Instability.P1Flow P1Flow.Emission P1Flow.Cutoff P1Flow.Model TestSpace Strip
open Helmholtz.HourD
open Helmholtz.Instability.Patch.WFC1
open WFC1 WFC1.RigidStrip
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 2048

variable {A : Op ℂ LocalOp} {B : ℂ → ℂ} (lee : LeeFlow (Phase ℂ))
    {e : OrthonormalBasis (Fin 2) ℝ ℂ} {P D : CompOp ℂ LocalOp}
    {H : Radial.Profile} {ν : Measure Triple}

include lee in
theorem b8_lens_estimates (w : WeylBounds e A P D) (weyl : SchwartzDisk.Realization A P D)
    (hB : Hankel.Outgoing B) (c : ClassicalFacts H)
    (hj : BesselNormalization H) (ex : Source.ExteriorExpansion) (hs : Source.SameHankel B H)
    (ck : Source.CompactKernel) (gps : Source.PlaneEstimate)
    (pr : LocalPrinciple A lee) (loc : Localization A) (ps : Pseudolocal A)
    (i : InteriorRegularity) (g : GreenTesting) (disk : OffWindow.DiskEstimates A)
    (law : Surface.AreaFormula ν) {U : SphereChart (Waves ν)} (harm : Surface.SpectralData U)
    (cal : Surface.StandardChart U) :
    ∃ F : ℝ → DiskOp,
      (∀ k : ℝ, 1 ≤ k → Represents area (F k) (radial coordinates k⁻¹ (Source.fill B)) ∧
        GPSDirect k⁻¹ (F k) ∧ FreeSourceLaw k (F k)) ∧
      ∀ (r p : ℕ) (h : LensData r p),
        OddWindow (diskModel h.model) F r ∧ GeneratorRange (diskModel h.model) F := by
  obtain ⟨ι,hi,⟨a⟩⟩ := arc_basis
  letI : Countable ι := hi
  have pairing := weyl.uncut
  have sr := disk.standard loc
  obtain ⟨wl,rt⟩ := Surface.complete_round w.sequences.2.2 pairing pr loc ps i g sr law harm cal
  have hb := Source.fill_same hs
  have hf := Source.fundamental c hb
  have hn := Source.normal_fill hs hj
  have hx := Source.outgoing_fill hB
  obtain ⟨F,hF⟩ := Source.family ck c hb (Source.monotone_volume c hb gps)
  have hw : ∀ K : Mask ℂ, Realizes volume (density nearDiagonal) K → WeylTest coordinates K A :=
    fun _ hm => masked_of_uncut pairing hm
  have opt : Optics F A lee (Source.fill B) :=
    ⟨hw,w.sequences.2.2,pr,loc,ps,hx,hn,hf,hF,i,g,disk_gradient⟩
  have step : ProjectionSteps A (Source.fill B) lee U :=
    projections sr wl rt (pairing_of_uncut pairing)
  obtain ⟨hp,hd⟩ := pairing.model weyl.products
  refine ⟨F,fun k hk => ⟨(hF k hk).1,(hF k hk).2,
    Source.law c ex hb (zero_lt_one.trans_le hk) (hF k hk).1⟩,?_⟩
  intro r p h
  obtain ⟨bg,hb',_⟩ := WFC1.disk_margin h
  obtain ⟨δ,m⟩ := margin_exists h
  have inputs := projected_inputs opt step m
  have paths := WFC1.strip_of_inputs h F A (select δ) U lee (fun k hk => (hF k hk).2) inputs
  have pieces := WFC1.chart_from_realization h F A (select δ) U lee paths
  have window := WFC1.window_of_chart h F A (select δ) U (fun k hk => (hF k hk).2) pieces
  have odd := WFC1.odd_on_disk a h F A (select δ) hf hF window
  have gen : LogarithmicBound a F (diskModel h.model) := by
    intro kMin j
    exact lens_generator a lee h w hw hp hd hx hn hf hF kMin j
  exact ⟨odd_window a (diskModel h.model) F bg hb' (fun k hk => (hF k hk).2) odd,
    generator_range a (diskModel h.model) F bg hb' hn hf hF gen⟩

#print axioms b8_lens_estimates
end Helmholtz.Instability.P1HS.Cone.Manuscript
end

noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct Real Topology
namespace Helmholtz.Instability.P1HS.Cone
open _root_.Helmholtz.Instability.P1Flow P1Flow.Emission P1Flow.Cutoff P1Flow.Model TestSpace Strip
open Helmholtz.HourD
open Helmholtz.Instability.Patch.WFC1
open WFC1 WFC1.RigidStrip
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 2048


open Helmholtz.Data Helmholtz.Critical Helmholtz.Critical.WFC0
variable {A : Op ℂ LocalOp} {B : ℂ → ℂ} (lee : LeeFlow (Phase ℂ))
    {e : OrthonormalBasis (Fin 2) ℝ ℂ} {P D : CompOp ℂ LocalOp}
    {H : Radial.Profile} {ν : Measure Triple}

variable {T : Forward} {ε : ℝ}

open Helmholtz.StaticConstruction.Standard
open Helmholtz.Nontrapping.ShellGain
open Helmholtz.Nontrapping.PhysicalPrior
open Helmholtz.Nontrapping.ShellGain.Elliptic
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Paper.Window (HankelProfile)

open Helmholtz.Simple.Diff.Regularization
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Concentration.Shortening.Rounding.Trace (contrast lifted powerEnergy)
open Helmholtz.Concentration.Shortening.Rounding.Evolution (SurfaceTheorem SignedCollar)
open Helmholtz.Nontrapping.ShellGain.Annulus (Annular general)
open Helmholtz.Concentration.Shortening.Rounding.Trace (SmoothComposition)
open scoped ContDiff Topology
open Helmholtz.Main
open Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Nontrapping.ShellGain.Arc.Flat (MultiplicativeTrace)
include lee in
theorem public_b8 {Q : Quantizer}
    (shortening : SurfaceTheorem) (tube : SignedCollar) (composition : SmoothComposition)
    (c : ClassicalFacts H) (p : Fixed.Left Q) (z : Fixed.Composition Q)
    (f : Fixed.Functional Q) (t : Fixed.ScalarTaylor) (l : Fixed.Lower Q)
    (speed : Terminal.FiniteSpeed) (lap : FreeLAP H) (spec : PositiveSpectralTheorem)
    (hankel : ∃ V, HankelProfile 1 (H 0) V) (poisson : HourD.B8.PoissonRegularity)
    (w : WeylBounds e A P D) (weyl : SchwartzDisk.Realization A P D)

    (pr : LocalPrinciple A lee) (loc : Localization A) (ps : Pseudolocal A)
    (i : InteriorRegularity) (disk : OffWindow.DiskEstimates A)
    (law : Surface.AreaFormula ν) {U : SphereChart (Waves ν)} (harm : Surface.SpectralData U)
    (cal : Surface.StandardChart U)
    (criterion : ConjugateCriterion) (fixedJacobi : VariationB8.FixedTimeJacobi) (hw : PolarJacobiFormula)
    (hl : SantaloIdentity) (trace : MultiplicativeTrace) :
    ∃ (F : Forward) (K : Helmholtz.Main.Angular.KernelFamily), Helmholtz.Main.Unified F K := by
  obtain ⟨F,h,_,_⟩ := paper_with_adaptive_window lee shortening tube composition c p z f t l
    speed lap spec hankel poisson w weyl pr loc ps i disk law harm cal
    criterion fixedJacobi hw hl trace
  obtain ⟨K,hK⟩ := Helmholtz.Main.Angular.angular_kernel c h.results.physical
  obtain ⟨J,hJ,est⟩ := Manuscript.b8_lens_estimates (lee:=lee) w weyl
    HankelDecay.Horizontal.column_outgoing c (Source.BesselFlux.normalization c)
    (Source.exterior_proved c) (HankelDecay.Horizontal.column_same c)
    Source.compact_kernel_proved (Source.Multiplier.plane_of_green c)
    pr loc ps i ProbeEnergy.tested disk law harm cal
  have linked := Manuscript.link_lenses h.results hK J (fun k hk => (hJ k hk).2) est
  exact ⟨F,K,Helmholtz.Main.assemble h hK linked⟩

#print axioms public_b8
end Helmholtz.Instability.P1HS.Cone
end
