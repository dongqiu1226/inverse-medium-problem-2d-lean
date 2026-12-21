import WFC3FinishDetection
import NextD1Critical
import WFB3FinishForward
import FinishAAnalytical

/-! main.tex 300–348. The physical map can be specified in advance.
Alternatively choose it once on all smooth media, before prescribing
the size of the class, the rate exponents or any of the frequencies. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct Real Topology ContDiff
namespace Helmholtz.Instability.P1HS.Cone
open P1Flow P1Flow.Emission P1Flow.Cutoff P1Flow.Model TestSpace Helmholtz.Data Strip
open Helmholtz.Critical Helmholtz.Critical.WFC0 Helmholtz.HourD
open Helmholtz.Nontrapping.ShellGain
open Helmholtz.Nontrapping.ShellGain.Elliptic
open Helmholtz.Instability.Patch.WFC1
open WFC1 WFC1.RigidStrip
open Helmholtz.StaticConstruction.Standard
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
  (FreeLAP PositiveSpectralTheorem)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.Terminal (FiniteSpeed)
open Helmholtz.Paper.Window (HankelProfile)
open Helmholtz.Simple.Diff.Regularization (smooth_map FixedIncident)
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 2048

variable {A : Op ℂ LocalOp} {B : ℂ → ℂ} {lee : LeeFlow (Phase ℂ)}
    {e : OrthonormalBasis (Fin 2) ℝ ℂ} {P D : CompOp ℂ LocalOp}
    {H : Radial.Profile} {ν : Measure Triple} {U : SphereChart (Waves ν)}
    {Q : Quantizer}
    (w : WeylBounds e A P D) (pairing : UncutPairing A) (rules : ProductRules A P D)
    (hB : Hankel.Outgoing B) (c : ClassicalFacts H) (o : CoreOptics)
    (hj : BesselNormalization H) (ex : Source.ExteriorExpansion) (hs : Source.SameHankel B H)
    (ck : Source.CompactKernel) (gps : Source.PlaneEstimate)
    (pr₀ : LocalPrinciple A lee) (loc : Localization A) (ps : Pseudolocal A)
    (i : InteriorRegularity) (g : GreenTesting) (sr : OffWindow.StandardRules A)
    (law : Surface.AreaFormula ν) (spec : Surface.SpectralData U)
    (cal : Surface.StandardChart U)
    (left : Fixed.Left Q) (comp : Fixed.Composition Q) (func : Fixed.Functional Q)
    (tay : Fixed.ScalarTaylor) (lo : Fixed.Lower Q)
    (speed : FiniteSpeed) (lap : FreeLAP H) (spectral : PositiveSpectralTheorem)
    (hankel : ∃ F, HankelProfile 1 (H 0) F)

include w pairing rules hB c o hj ex hs ck gps pr₀ loc ps i g sr law spec cal
  left comp func tay lo speed lap spectral hankel

theorem theorem_1_3 {T : Forward} {ε : ℝ} (he : 0 < ε)
    (hT : Acoustic.ForwardProblem {n | small actual ε n} T) :
    Conclusion ε T ∧ Detection ε T ∧
      ∀ p θ : ℝ, 0 < p → 0 < θ → Corollary ε p θ T := by
  have analysis := Helmholtz.Main.analytical left comp func tay lo speed lap spectral hankel
  obtain ⟨h,cor⟩ := critical_measured he w pairing rules hB c o hj ex hs ck gps hT
    pr₀ loc ps i g sr law spec cal analysis
  exact ⟨h,h.detection c hT,cor⟩

theorem corollary_1_1 {T : Forward} {ε p θ : ℝ} (he : 0 < ε)
    (hT : Acoustic.ForwardProblem {n | small actual ε n} T) (hp : 0 < p) (ht : 0 < θ) :
    Corollary ε p θ T := by
  have h := theorem_1_3 w pairing rules hB c o hj ex hs ck gps pr₀ loc ps i g sr law
    spec cal left comp func tay lo speed lap spectral hankel he hT
  exact h.2.2 p θ hp ht

/-- One forward map for all the critical classes. -/
theorem critical_all_classes (d : FixedIncident) :
    ∃ T : Forward, Acoustic.ForwardProblem {n | ContDiff ℝ ∞ n.n} T ∧
    ∀ ε : ℝ, 0 < ε → Conclusion ε T ∧ Detection ε T ∧
      ∀ p θ : ℝ, 0 < p → 0 < θ → Corollary ε p θ T := by
  obtain ⟨T,hT⟩ := smooth_map (U:={n : Medium | ContDiff ℝ ∞ n.n}) d ex c
    (fun _ h => h)
  refine ⟨T,hT,?_⟩
  intro ε he
  exact theorem_1_3 w pairing rules hB c o hj ex hs ck gps pr₀ loc ps i g sr law
    spec cal left comp func tay lo speed lap spectral hankel he (fun n hn => hT n hn.1)

#print axioms theorem_1_3
#print axioms corollary_1_1
#print axioms critical_all_classes
end Helmholtz.Instability.P1HS.Cone
end
