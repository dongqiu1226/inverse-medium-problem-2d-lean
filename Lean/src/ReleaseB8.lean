import PublicB8
import FinishCrossGeometryHS
import LowerPhysics
import ExpB8
import SantaloB8
import LensB8
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open MeasureTheory Set Metric
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.Diff.Smoothing
open Helmholtz.Simple.Upper.Uniform (RealCoefficients ActualRemainder)
open Helmholtz.HourD (ClassicalFacts)
open Helmholtz.Paper.Window (HankelProfile)
open Helmholtz.Simple.OpticalComparison (period)
open scoped Real ContDiff
open Helmholtz.Simple.Upper.Uniform (ArcEstimate HilbertSchmidtEstimate lemma_5_7_hilbert_schmidt)
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096

def FullApproximation {H : Radial.Profile} (F : Forward) (c : ClassicalFacts H)
    (a : ∃ V, HankelProfile 1 (H 0) V) : Prop :=
  ∀ (S : Set Medium) (l : ℕ) (β M : ℝ), S.Nonempty → SimpleFamily S →
    0 < β → β ≤ 1 → 0 ≤ M → 5 ≤ (l:ℝ)+β → S ⊆ Diff.regular l β M →
    ∃ (U : Set Medium) (A : ℝ) (hU : SimpleFamily U) (γ : ℝ) (d : Collar hU γ),
      1 ≤ A ∧ U ⊆ Diff.regular l β M ∧ SmoothBound U A ∧ Approx S U ∧
      Acoustic.ForwardProblem U F ∧ RealCoefficients d ∧
      ∃ (s : Survey) (o : Observation) (C B : ℝ),
        o.green = chosenGreenE c (Helmholtz.Main.HankelJets.two_orders c.relations
          c.hankel (Classical.choose_spec a)) ∧ 0 < C ∧ 0 < B ∧
        (∀ n ∈ U, ∀ k : ℝ, 1 ≤ k → ActualRemainder d o C B n k) ∧
        (∀ n ∈ U, ∀ m ∈ U,
          2*π*(∫ x in ball (0:Plane) (reference d).b, (Real.sqrt (n.n x)-Real.sqrt (m.n x))^2) ≤
          PhaseLift.energy (period (reference d).b) (PhaseLift.tangent (timeGap (reference d) n m))) ∧
        GeometricSurvey d s o F ((l:ℝ)+β) ∧ NativeClippingAt (reference d) U F ((l:ℝ)+β) ∧
        ArcEstimate s U ∧ HilbertSchmidtEstimate s U

/-- Keep the calibration, Green function, remainder constants, survey and
clipping on the same approximating family. The stationary phase bound now
uses ordinary derivatives with a common total budget. The Hilbert–Schmidt
operator exists for every real disk L² input before any boundedness test. -/
theorem CommonApproximation.arc_and_hs {H : Radial.Profile} {F : Forward}
    {c : ClassicalFacts H} {a : ∃ V, HankelProfile 1 (H 0) V}
    (h : CommonApproximation F c a) :
  FullApproximation F c a := by
  intro S l β M hne hs hb hv hM hm hr
  obtain ⟨U,A,hU,γ,d,hA,hu,hsmooth,happrox,hF,hcoeff,s,o,C,B,
    hgreen,hC,hB,hrem,hrigid,hgeo,hclip⟩ := h S l β M hne hs hb hv hM hm hr
  exact ⟨U,A,hU,γ,d,hA,hu,hsmooth,happrox,hF,hcoeff,s,o,C,B,
    hgreen,hC,hB,hrem,hrigid,hgeo,hclip,hgeo.arcs.derivatives,
    lemma_5_7_hilbert_schmidt hgeo.valid⟩

#print axioms CommonApproximation.arc_and_hs
end Helmholtz.Simple.Upper.Incoming.Boundary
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
theorem complete_readings_b8 {Q : Quantizer}
    (shortening : SurfaceTheorem) (tube : SignedCollar) (composition : SmoothComposition)
    (c : ClassicalFacts H) (p : Fixed.Left Q) (z : Fixed.Composition Q)
    (f : Fixed.Functional Q) (t : Fixed.ScalarTaylor) (l : Fixed.Lower Q)
    (speed : Terminal.FiniteSpeed) (lap : FreeLAP H) (spec : PositiveSpectralTheorem)
    (hankel : ∃ V, HankelProfile 1 (H 0) V) (poisson : HourD.B8.PoissonRegularity)
    (w : WeylBounds e A P D) (weyl : SchwartzDisk.Realization A P D)

    (pr : LocalPrinciple A lee) (loc : Localization A) (ps : Pseudolocal A)
    (i : InteriorRegularity) (left : OffWindow.OrdinaryLeft)
    (localLeft : OffWindow.LeftLocal A) (unit : OffWindow.UnitCutoff A)
    (infty : OffWindow.InfinityPrinciple A) (support : OffWindow.WeylSupport A)
    (law : Surface.AreaFormula ν) {U : SphereChart (Waves ν)} (harm : Surface.SpectralData U)
    (cal : Surface.StandardChart U)
    (expvol : ExpB8.ExponentialVolume) (fixedJacobi : VariationB8.FixedTimeJacobi)
    (direct : SantaloB8.DirectSantalo) (trace : MultiplicativeTrace) :
    ∃ (F : Forward) (K : Helmholtz.Main.Angular.KernelFamily), Helmholtz.Main.Unified F K ∧
      (∃ η : ℝ, 0 < η ∧ ∀ (j : ℕ) (β ε : ℝ), 0 < β → β ≤ 1 →
        5 ≤ (j:ℝ)+β → 0 < ε → ε ≤ η →
          Helmholtz.Interfaces.SimpleFamily (Helmholtz.P1S5Flow.smallClass j β ε) ∧
          Helmholtz.Acoustic.ForwardProblem (Helmholtz.P1S5Flow.smallClass j β ε) F ∧
          ∀ D b : ℝ, 0 < D → 0 < b →
            Helmholtz.Simple.Diff.LowerAudit.LowerRates j β ε D b) ∧
      FullApproximation F c hankel ∧
      ∀ ε : ℝ, 0 < ε → Helmholtz.Critical.WFC0.B8Moving.AdaptiveConclusion ε F := by
  have criterion := ExpB8.criterion expvol
  have hw := PolarB8.from_local_jacobian (ExpB8.local_jacobian expvol) (jacobi_sign_of_criterion criterion)
  have hl := MeasureB8.santalo_identity (SantaloB8.recover_chart direct)
  let disk : OffWindow.DiskEstimates A :=
    ⟨left,localLeft,unit,infty,OffWindow.cut_regular_b8 w weyl,support⟩
  obtain ⟨F,h,geometry,adaptive⟩ := paper_with_adaptive_window lee shortening tube composition c p z f t l
    speed lap spec hankel poisson w weyl pr loc ps i disk law harm cal
    criterion fixedJacobi hw hl trace
  obtain ⟨K,hK⟩ := Helmholtz.Main.Angular.angular_kernel c h.results.physical
  obtain ⟨J,hJ,est⟩ := Manuscript.b8_lens_estimates (lee:=lee) w weyl
    HankelDecay.Horizontal.column_outgoing c (Source.BesselFlux.normalization c)
    (Source.exterior_proved c) (HankelDecay.Horizontal.column_same c)
    Source.compact_kernel_proved (Source.Multiplier.plane_of_green c)
    pr loc ps i ProbeEnergy.tested disk law harm cal
  have linked := Manuscript.link_lenses h.results hK J (fun k hk => (hJ k hk).2) est
  obtain ⟨η,hη,lower⟩ := Helmholtz.Simple.Diff.LowerAudit.lower_physics c poisson hankel
    (jacobi_sign_of_criterion criterion) (VariationB8.normal_variation fixedJacobi) hw hl trace
  refine ⟨F,K,Helmholtz.Main.assemble h hK linked,⟨η,hη,?_⟩,geometry.arc_and_hs,adaptive⟩
  intro j β ε hb hv hm he hε
  obtain ⟨hs,_,estimates⟩ := lower j β ε hb hv hm he hε
  exact ⟨hs,physical_restrict hv hm Helmholtz.Simple.Diff.small_regular h.results.physical,estimates⟩

#print axioms complete_readings_b8
end Helmholtz.Instability.P1HS.Cone
end


