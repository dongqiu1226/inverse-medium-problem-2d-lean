import HourCriticalFamily
import HourCRealization
import HourFCompletion
import HourFPairing

noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct Real Topology
namespace Helmholtz.Instability.P1HS.Cone
open P1Flow P1Flow.Emission P1Flow.Cutoff P1Flow.Model TestSpace Helmholtz.Data Strip
open Helmholtz.Critical Helmholtz.Critical.WFC0 Helmholtz.HourD
open Helmholtz.Nontrapping.ShellGain
open Helmholtz.Instability.Patch.WFC1
open WFC1 WFC1.RigidStrip
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {A : Op ℂ LocalOp} {B : ℂ → ℂ} {lee : LeeFlow (Phase ℂ)}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]


theorem projections {U : SphereChart E} (sr : OffWindow.StandardRules A)
    (wl : WeylLocal A) (rt : RoundTheory A U) (pa : PairingTheory A) :
    ProjectionSteps A B lee U := by
  intro F o r p h δ m
  exact ⟨OffWindow.realized o m sr,fun J _ a _ => distant_uniform o m wl rt pa J a⟩

theorem critical_physical
    {e : OrthonormalBasis (Fin 2) ℝ ℂ} {P D : CompOp ℂ LocalOp}
    {ε : ℝ} {T : Forward} (he : 0 < ε)
    (w : WeylBounds e A P D)
    (hw : ∀ K : Mask ℂ, Realizes volume (density nearDiagonal) K → WeylTest coordinates K A)
    (pairing : UncutPairing A) (rules : ProductRules A P D)
    (hB : Hankel.Outgoing B) {H : Radial.Profile} (c : ClassicalFacts H) (o : OpticalFacts)
    (hj : BesselNormalization H) (ex : Source.ExteriorExpansion) (hs : Source.SameHankel B H)
    (ck : Source.CompactKernel) (gps : Source.MonotoneSourceEstimate (Source.fill B))
    (hT : Acoustic.ForwardProblem {n | small actual ε n} T)
    (pr : LocalPrinciple A lee) (loc : Localization A) (ps : Pseudolocal A)
    (i : InteriorRegularity) (g : GreenTesting) (j : GradientPlancherel)
    {U : SphereChart E} (sr : OffWindow.StandardRules A)
    (wl : WeylLocal A) (rt : RoundTheory A U) 
    (rows : RowInputs {n | small actual ε n} T) :
    Conclusion ε T ∧ ∀ p θ : ℝ, 0 < p → 0 < θ → Corollary ε p θ T := by

  exact critical_family he w hw pairing rules hB c o hj ex hs ck gps hT pr loc ps i g j
    (projections sr wl rt (pairing_of_uncut pairing)) rows

end Helmholtz.Instability.P1HS.Cone
end
