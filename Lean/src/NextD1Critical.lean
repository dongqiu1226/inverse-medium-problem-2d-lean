import WFC2FinishGPS
import WFC1FinishLarge
import NextA2Optics
import WFC2NextGradient
import WFC1NextRules
import WFC2NextKernel
import WFC3NextFamily
import NextD1Kernel

/-! Theorem 1.3 and Corollary 1.1 for a fixed physical forward map.
The shared class, the common resolvents, the signed smoothing measure
and both row estimates are constructed before applying the diagonal
argument. Only the chart rules for arbitrary ordinary symbols enter here. -/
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


open Helmholtz.Nontrapping.ShellGain.Elliptic

theorem critical_measured
    {e : OrthonormalBasis (Fin 2) ℝ ℂ} {P D : CompOp ℂ LocalOp}
    {ε : ℝ} {T : Forward} (he : 0 < ε)
    (w : WeylBounds e A P D)
    (pairing : UncutPairing A) (rules : ProductRules A P D)
    (hB : Hankel.Outgoing B) {H : Radial.Profile} (c : ClassicalFacts H) (o : CoreOptics)
    (hj : BesselNormalization H) (ex : Source.ExteriorExpansion) (hs : Source.SameHankel B H)
    (ck : Source.CompactKernel) (gps : Source.PlaneEstimate)
    (hT : Acoustic.ForwardProblem {n | small actual ε n} T)
    (pr₀ : LocalPrinciple A lee) (loc : Localization A) (ps : Pseudolocal A)
    (i : InteriorRegularity) (g : GreenTesting)
    {ν : Measure Triple} {U : SphereChart (Waves ν)} (sr : OffWindow.StandardRules A)
    (law : Surface.AreaFormula ν) (spec : Surface.SpectralData U)
    (cal : Surface.StandardChart U)
    (ac : Arc.Analytical H) :
    Conclusion ε T ∧ ∀ p θ : ℝ, 0 < p → 0 < θ → Corollary ε p θ T := by
  obtain ⟨wl,rt⟩ := Surface.complete_round w.sequences.2.2 pairing pr₀ loc ps i g sr law spec cal
  have volume_bound := Source.monotone_volume c (Source.fill_same hs) gps
  obtain ⟨V,G,hc,eligible,hS,cap,raw⟩ := critical_raw_exists he o.expand c hj ac Arc.seed_kernel
  obtain ⟨C,hC,grad⟩ := poisson_gradient
  have hw : ∀ K : Mask ℂ, Realizes volume (density nearDiagonal) K → WeylTest coordinates K A :=
    fun _ hm => masked_of_uncut pairing hm
  exact critical_raw he w hw pairing rules hB c o.expand hj ex hs ck volume_bound hT pr₀ loc ps i g disk_gradient sr wl
    rt grad hC (by norm_num : (0:ℝ) < 1/4)
    (by norm_num : (3:ℝ)/2 < 8) hc eligible hS cap raw

#print axioms critical_measured
end Helmholtz.Instability.P1HS.Cone
end
