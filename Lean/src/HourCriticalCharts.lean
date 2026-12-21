import HourCriticalRaw
import HourAClosure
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

theorem critical_charts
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
    {κ : Type*} [PseudoMetricSpace κ] {N : ℕ} {δ a b J h₀ K k₀ C₀ P₀ B₀ A₀ : ℝ}
    {μ : Measure Plane} [IsProbabilityMeasure μ]
    (X : Charts κ N {n | small actual ε n} δ a b J h₀)
    (e₀ : X.Bands V μ G L K k₀ d C₀)
    (hk : 0 ≤ K) (h₀' : 0 ≤ C₀) (hp : 0 ≤ P₀) (hb : 0 ≤ B₀)
    (ha : 0 ≤ A₀) (hs₀ : SplitCost A₀)
    (hJ : Nontrapping.WindowCommutators.Stone.Sc.measuredCost P₀ a b B₀
      (2*replCost A₀ K b C₀ (3*ε)) ≤ J)
    (r : X.Readings V μ P₀ B₀) :
    Conclusion ε T ∧ ∀ p θ : ℝ, 0 < p → 0 < θ → Corollary ε p θ T := by
  have hu : ∀ u ∈ {n | small actual ε n}, ∀ x, |u.n x| ≤ (1:ℝ) := by
    intro u h x
    have ht := h.2.2.1 x
    exact abs_le.mpr ⟨by linarith [ht.1],ht.2.1⟩
  obtain ⟨cap,raw⟩ := X.sobolev c e₀ hk h₀' hp hb he.le
    (fun _ hu => Band.critical_prior hu) hu ha hs₀ hJ r
  exact critical_raw he w hw pairing rules hB c o hj ex hs ck gps hT pr₀ loc ps i g j
    sr wl rt grad hC hd hL hc eligible hS cap raw
end Helmholtz.Instability.P1HS.Cone
end
