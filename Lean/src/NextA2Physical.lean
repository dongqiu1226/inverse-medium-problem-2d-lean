import NextA2Band

/-! Obtain the physical measurements for the original and smoothed
media, uniformly in both members of the near-diagonal class. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc
open Set MeasureTheory Filter Elliptic
open Helmholtz.Data (Medium)
open Helmholtz.HourD (Operators media forward_compact physical_sobolev)
open Helmholtz.HourD.Flight (compactEscape regularized)
open Helmholtz.Paper.SmoothRows (smoothAt sourcePrior rho)
open Helmholtz.Nontrapping.PhysicalPrior (Sobolev)
open Helmholtz.Concentration.Virial (Coefficient)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open scoped Topology ContDiff

variable {S : Set Medium} {G U : Set Coeff} {l u L a b S₀ K k₀ d C Q W : ℝ}
    {μ : Measure Plane} [IsProbabilityMeasure μ]
    {Y : Radial.Profile} {D : Operators}

theorem Cohort.sobolev_prior (H : Cohort S G l u L) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1)
    (hw : 0 ≤ W) (hs : ∀ v ∈ S, Sobolev (5/2) W v) :
    PriorAt S μ (max u (3*W)) := by
  intro v hv h hh
  have h₁ := H.first _ (H.incl hv)
  have h₂ : DiskData v.n u 1 := ⟨h₁.cd.continuous,h₁.bound,H.exterior _ (H.incl hv)⟩
  exact mollify_prior forward_compact hμ h₂ (Or.inr (physical_sobolev hw (hs v hv)))
    (Real.rpow_nonneg hh.le rho)

theorem lipschitz_prior (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1)
    (hs : ∀ v ∈ S, Coefficient v.n W) : PriorAt S μ W := by
  intro v hv h hh
  exact Or.inl (mollify_sup hμ (hs v hv) (Real.rpow_nonneg hh.le rho))

/-- All terms here predate the selection of a frequency interval.
In particular no band mass bounds occur among the data. -/
structure Experiment (S : Set Medium) (G U : Set Coeff) (μ : Measure Plane)
    (Y : Radial.Profile) (D : Operators) (l u L S₀ K k₀ d : ℝ) : Prop where
  co : Cohort S G l u L
  geo : ∀ w ∈ G, Dynamics w
  flight : FlightData S G U μ d
  include_raw : media S ⊆ U
  reference : StaticConstruction.ReferenceRules
  finite : Terminal.FiniteSpeed
  physics : TimeGap.Physics Y U D S₀ k₀ K d
  size : 5 ≤ S₀
  escape : compactEscape (regularized μ G)
  poisson : ∃ C : ℝ, 0 ≤ C ∧ PoissonGradient C
  flat : FlatEstimates

namespace Experiment
variable (E : Experiment S G U μ Y D l u L S₀ K k₀ d)
include E

theorem band (ha : 0 < a) (hb : a ≤ b) (hq : 0 ≤ Q) (hp : PriorAt S μ Q) :
    PhysicalBand D μ S U S₀ K k₀ d a b := by
  obtain ⟨C,hC,hg⟩ := E.poisson
  exact physical_of_rows E.flight E.include_raw E.physics E.size ha hb
    (uniform_rows E.co E.geo E.flight E.include_raw E.reference E.finite E.physics E.size
      E.escape hg hC E.flat hq hp ha hb)

theorem sobolev_band (ha : 0 < a) (hb : a ≤ b) (hw : 0 ≤ W)
    (hs : ∀ v ∈ S, Sobolev (5/2) W v) : PhysicalBand D μ S U S₀ K k₀ d a b :=
  E.band ha hb ((zero_le_one.trans E.co.cap).trans (le_max_left _ _))
    (E.co.sobolev_prior E.flight.unit hw hs)

theorem sobolev_route {M N : ℕ} {χ : ℝ → ℝ} {ρ τ t : ℝ} {R : Requirement}
    (p : Plan S G μ l u ρ τ t R χ M N)
    (ha : 0 < a) (hb : a < b) (route : p.Route D a b)
    (hw : 0 ≤ W) (hs : ∀ v ∈ S, Sobolev (5/2) W v) :
    RowCap S D 1 2 ∧ RawBlock S D :=
  p.sobolev ha hb route (E.sobolev_band ha hb.le hw hs) E.physics.classical
    E.physics.bounded.nonneg hw hs (fun x hx => (E.co.first _ (E.co.incl hx)).bound)

end Experiment
end Helmholtz.Nontrapping.ShellGain.Arc
end
