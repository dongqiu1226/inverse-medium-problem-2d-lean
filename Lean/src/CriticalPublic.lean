import PublicB8
import PublicWindows
import DirectRows41
import LensB8
import B8Interior
import PhysicalLocal
import WFC1FinishSphere
import WFC1FinishPropagation
import DetectorB9

noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct Real Topology
namespace Helmholtz.Instability.P1HS.Cone
open Helmholtz.Instability.P1Flow P1Flow.Emission P1Flow.Cutoff P1Flow.Model TestSpace Strip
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


open Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
include lee in
theorem section_six_b10 {Q : Quantizer}
    (shortening : SurfaceTheorem) (tube : SignedCollar) (composition : SmoothComposition)
    (c : ClassicalFacts H) {d j : ℕ}
    (hG : ScalarGreen) (lq : Fixed.Euclidean.Linear Q) (leftQ : Fixed.Left Q)
    (hQ : WeakFourier Q d) (ht : BinaryTaylor Q j) (g : Fixed.Euclidean.Positive Q)
    (speed : Terminal.FiniteSpeed) (lap : FreeLAP H) (spec : PositiveSpectralTheorem)
    (hankel : ∃ V, HankelProfile 1 (H 0) V) (poisson : HourD.B8.PoissonRegularity)
    (w : WeylBounds e A P D) (weyl : SchwartzDisk.Realization A P D)

    (pde : PhysicalPropagation.InteriorTheory) (loc : Localization A) (ps : Pseudolocal A)
    (left : OffWindow.OrdinaryLeft)
    (localLeft : OffWindow.LeftLocal A) (unit : OffWindow.UnitCutoff A)
    (infty : OffWindow.InfinityPrinciple A) (support : OffWindow.WeylSupport A)
    (law : Surface.AreaFormula ν) (basis : Surface.HarmonicBasis ν)
    (cal : Surface.StandardChart basis.chart) :
    ∃ J : ℝ → DiskOp,
      (∀ k : ℝ, 1 ≤ k →
        Represents area (J k) (radial coordinates k⁻¹ (Source.fill HankelDecay.Horizontal.column)) ∧
        GPSDirect k⁻¹ (J k) ∧ FreeSourceLaw k (J k)) ∧
      (∀ (r p : ℕ) (h : LensData r p),
        Manuscript.OddWindow (diskModel h.model) J r ∧
        Manuscript.GeneratorRange (diskModel h.model) J) ∧
      (∃ F : Forward, Acoustic.ForwardProblem differentiableMedia F) ∧
      ∀ F : Forward, Acoustic.ForwardProblem differentiableMedia F →
        Helmholtz.Main.HighWindowFailure F ∧
        ∀ ε : ℝ, 0 < ε → Helmholtz.Critical.WFC0.B8Moving.SameDiagonal ε F := by
  have rules := physical_rules hG lq leftQ hQ ht g
  obtain ⟨R,p,z,f,t,l⟩ := rules.reduce
  have rows := Block41.Rows41.direct shortening tube composition c p z f t l speed lap spec hankel poisson
  let disk : OffWindow.DiskEstimates A :=
    ⟨left,localLeft,unit,infty,OffWindow.cut_regular_b8 w weyl,support⟩
  have same := HankelDecay.Horizontal.column_same c
  obtain ⟨J,hJ,est⟩ := Manuscript.b8_lens_estimates (lee:=lee) w weyl
    HankelDecay.Horizontal.column_outgoing c (Source.BesselFlux.normalization c)
    (Source.exterior_proved c) same Source.compact_kernel_proved
    (Source.Multiplier.plane_of_green c) (pde.principle loc lee) loc ps
    (Source.LocalGraph.regular c) ProbeEnergy.tested disk law basis.spectral cal
  obtain ⟨F,hF,_⟩ := one_map (Helmholtz.HourD.B8.fixed_from_poisson c poisson)
    (Source.exterior_proved c) c
  refine ⟨J,hJ,est,⟨F,hF⟩,?_⟩
  intro T hT
  have hn := Source.normal_fill same (Source.BesselFlux.normalization c)
  have hf := Source.fundamental c (Source.fill_same same)
  have all (ε : ℝ) (he : 0 < ε) :
      Helmholtz.Critical.WFC0.B8Moving.SameDiagonal ε T ∧
      ∀ p θ : ℝ, 0 < p → 0 < θ → Corollary ε p θ T := by
    have phys : Acoustic.ForwardProblem {n | small actual ε n} T := by
      intro n h
      have hr : ContDiff ℝ ∞ n.n := h.1
      exact hT n (show n ∈ differentiableMedia from
        hr.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by norm_num))
    have win (q : ℕ) (hq : 2 ≤ (q:ℝ)) {p : ℕ} (h : LensData (q^2) p) :
        Windows h T ε q :=
      Manuscript.windows_from_public hn hf hJ phys q hq h (est _ _ h).1 (est _ _ h).2
    have diag := Helmholtz.Critical.WFC0.B8Moving.adaptive_of_rows c rows he phys win
    exact ⟨Helmholtz.Critical.WFC0.B8Moving.simultaneous_detector c phys diag,
      fun _ _ hp hθ => assemble_fixed T he hp hθ win⟩
  refine ⟨?_,fun ε he => (all ε he).1⟩
  intro ε he
  obtain ⟨det,cor⟩ := all ε he
  obtain ⟨window,signal⟩ := det.project
  exact ⟨window.ordinary,signal,cor⟩

#print axioms section_six_b10
end Helmholtz.Instability.P1HS.Cone
end



