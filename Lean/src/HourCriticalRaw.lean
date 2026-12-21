import HourCriticalPhysical
import HourAOutcome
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

theorem critical_raw
    {e : OrthonormalBasis (Fin 2) ℝ ℂ} {P D : CompOp ℂ LocalOp}
    {ε : ℝ} {T : Forward} (he : 0 < ε)
    (w : WeylBounds e A P D)
    (hw : ∀ K : Mask ℂ, Realizes volume (density nearDiagonal) K → WeylTest coordinates K A)
    (pairing : UncutPairing A) (rules : ProductRules A P D)
    (hB : Hankel.Outgoing B) {H : Radial.Profile} (c : ClassicalFacts H) (o : OpticalFacts)
    (hj : BesselNormalization H) (ex : Source.ExteriorExpansion) (hs : Source.SameHankel B H)
    (ck : Source.CompactKernel) (gps : Source.MonotoneSourceEstimate (Source.fill B))
    (hT : Acoustic.ForwardProblem {n | small actual ε n} T)
    (pr₀ : LocalPrinciple A lee) (loc : Localization A) (ps : Pseudolocal A)
    (i : InteriorRegularity) (g : GreenTesting) (j : GradientPlancherel)
    {U : SphereChart E} (sr : OffWindow.StandardRules A)
    (wl : WeylLocal A) (rt : RoundTheory A U) 
    {G : Set (Plane → ℝ)} {V : Operators} {d L C : ℝ}
    (grad : PoissonGradient C) (hC : 0 ≤ C) (hd : 0 < d) (hL : 3/2 < L)
    (hc : PhysicalCuts V G L) (eligible : ∀ m ∈ G, WaveWindow.Control.Eligible d m)
    (hS : media {n | small actual ε n} ⊆ G)
    (hr : RowCap {n | small actual ε n} V 1 2)
    (raw : RawBlock {n | small actual ε n} V) :
    Conclusion ε T ∧ ∀ p θ : ℝ, 0 < p → 0 < θ → Corollary ε p θ T := by

  let S := {n | small actual ε n}
  have hb : ∀ u ∈ S, ∀ x, 1/2 ≤ u.n x ∧ u.n x ≤ 1 :=
    fun u hu x => ⟨(hu.2.2.1 x).1.le,(hu.2.2.1 x).2.1⟩
  have pr := prior_h52_class o hb he.le (fun _ hu => Band.critical_prior hu)
  have rows := inputs c grad hC pr hd hL hc eligible hS hT
    (fun _ _ hlo _ => any_band hr hlo _) raw
  exact critical_physical he w hw pairing rules hB c o hj ex hs ck gps hT pr₀ loc ps i g j
    sr wl rt rows
end Helmholtz.Instability.P1HS.Cone
end
