import CoBandBridge
import ScMollifierSobolev

/- Paper lines 772–787. The signed two-dilate smoothing of the
earlier Section 4 construction is used, with the same radius h^ρ.
We derive the disjunction consumed by transfer_rows, including the
critical H^(5/2) endpoint without pointwise Taylor remainder. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ComplexConjugate
namespace Helmholtz.Paper.SmoothRows
open Helmholtz.Radial.Circle Helmholtz.Direct.Cut

open Helmholtz.Concentration.LocalResolvent
open Helmholtz.Concentration.Virial

open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

variable {μ : Measure Plane} [IsProbabilityMeasure μ]

def smoothAt (μ : Measure Plane) (n : Medium) (h : ℝ) : Medium :=
  mollify μ (h^rho) n

theorem physical_prior {D R M : ℝ} {G : Set Medium} (hf : ForwardCompact)
    (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1)
    (hdata : ∀ n ∈ G, DiskData n D R ∧ (Coefficient n D ∨ Sobolev52 n M)) :
    ∀ n ∈ G, ∀ h : ℝ, 0 < h → sourcePrior n (smoothAt μ n h) h (max D (3*M)) := by
  intro n hn h hh
  obtain ⟨hd,hp⟩ := hdata n hn
  exact mollify_prior (r:=h^rho) hf hμ hd hp (Real.rpow_nonneg hh.le _)

theorem sample_prior {a b H D R M : ℝ} {G : Set Medium}
    (hf : ForwardCompact) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1)
    (hdata : ∀ n ∈ G, DiskData n D R ∧ (Coefficient n D ∨ Sobolev52 n M)) :
    ∀ q : sample G a b H, sourcePrior q.1.1 (smoothAt μ q.1.1 q.1.2.1)
      q.1.2.1 (max D (3*M)) :=
  fun q => physical_prior hf hμ hdata _ q.2.1 _ q.2.2.1

#print axioms physical_prior
#print axioms sample_prior
end Helmholtz.Paper.SmoothRows
end
