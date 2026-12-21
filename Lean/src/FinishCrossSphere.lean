import FinishCrossSphereWindow

/-! main.tex 2298–2304 and 2511–2517, class C.
Choose the single physical free inverse before the lens and all windows.
No choice of angular basis is required of the caller. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct Real Topology
namespace Helmholtz.Instability.P1HS.Cone.Manuscript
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

include lee in
theorem manuscript_lens_estimates (w : WeylBounds e A P D) (weyl : SchwartzDisk.Realization A P D)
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
        OddWindow (diskModel h.model) F r ∧ GeneratorRange (diskModel h.model) F := by
  obtain ⟨ι,hi,⟨a⟩⟩ := arc_basis
  letI : Countable ι := hi
  obtain ⟨F,hF,hall⟩ := lens_estimates (lee:=lee) (basis:=a) w weyl hB c hj ex hs ck
    gps pde loc ps i g disk law harm cal
  have hb := Source.fill_same hs
  have hu := Source.fundamental c hb
  have hn := Source.normal_fill hs hj
  refine ⟨F,hF,?_⟩
  intro r p h
  obtain ⟨bg,hb',_⟩ := WFC1.disk_margin h
  obtain ⟨odd,gen⟩ := hall r p h
  exact ⟨odd_window a (diskModel h.model) F bg hb' (fun k hk => (hF k hk).2.1) odd,
    generator_range a (diskModel h.model) F bg hb' hn hu
      (fun k hk => ⟨(hF k hk).1,(hF k hk).2.1⟩) gen⟩

#print axioms manuscript_lens_estimates
end Helmholtz.Instability.P1HS.Cone.Manuscript
end
