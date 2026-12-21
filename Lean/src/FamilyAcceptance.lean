import StabilityAndBlock
noncomputable section
open Set Filter MeasureTheory
open Helmholtz.Data Helmholtz.HourD
open Helmholtz.Acoustic (ForwardProblem)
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
namespace Helmholtz.Main
set_option maxHeartbeats 4000000

theorem stability_from_euclidean {Y : Radial.Profile} {Q : Quantizer}
    (shortening : SurfaceTheorem) (tube : SignedCollar) (composition : SmoothComposition)
    (c : ClassicalFacts Y) (ordinary : Fixed.Euclidean.Rules Q)
    (speed : Terminal.FiniteSpeed) (lap : FreeLAP Y) (spec : PositiveSpectralTheorem)
    (hankel : ∃ V, HankelProfile 1 (Y 0) V) (poisson : B8.PoissonRegularity) :
    PhysicalStability ∧ Block41.Proposition41 := by
  obtain ⟨R,p,z,f,t,l⟩ := ordinary.reduce
  exact stability_and_block shortening tube composition c p z f t l speed lap spec hankel poisson

#print axioms stability_from_euclidean
end Helmholtz.Main
end

noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Direct.Comparison Helmholtz.Direct.Interpolation
open Helmholtz.Paper.SmoothRows (cutResolvent)
open Helmholtz.WaveWindow.Control (Eligible CutTotal)
open Helmholtz.HourD Helmholtz.WFA2
open Helmholtz.Nontrapping.PhysicalPrior (C11 Sobolev)
open Helmholtz.Nontrapping.ShellGain.Arc (stencilLaw law_unit)
open Helmholtz.Nontrapping (mediumProfile negativeNorm)
open Helmholtz.Continuation (FourierBallBound halfBall bandMean)
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Data (mismatch)
open Helmholtz2D.Radius (radius)
namespace Helmholtz.Main

variable {Y : Profile} {S : Set Data.Medium} {a b M K₀ α : ℝ}

namespace SectionThree
open Helmholtz.Concentration.Shortening.Rounding.Evolution (SurfaceTheorem SignedCollar)
open Helmholtz.Concentration.Shortening.Rounding.Trace (SmoothComposition)


theorem closure_from_family (shortening : SurfaceTheorem) (tube : SignedCollar)
    (composition : SmoothComposition) (c : ClassicalFacts Y)
    (ha : 0 < a) (hb : ∀ u ∈ S, ∀ x, a ≤ u.n x ∧ u.n x ≤ b)
    (hM : 0 ≤ M) (hp : ∀ u ∈ S, C11 M u ∨ Sobolev (5/2) M u) (hn : ∀ m ∈ limits S a b, Helmholtz.Concentration.Shortening.Rounding.Coarse.Nontrapping m) :
    (∃ H : ℝ, 0 < H ∧ SectionTwo.AllCuts (SectionTwo.enlarged (limits S a b) stencilLaw H)) ∧
    Joint (limits S a b) ∧
    ∀ α K₀ : ℝ, 0 < α → α < 1 → 0 < K₀ → MeasuredBand S α K₀ := by
  exact closure_to_data ⟨Helmholtz.Concentration.Shortening.Rounding.Coarse.Peano.linearPeano,
    shortening,tube,composition⟩ c
    (Helmholtz.Instability.P1HS.Cone.Source.BesselFlux.normalization c) ha hb hM hp
    (escapes_of_limits hb hn)

#print axioms closure_from_family
end SectionThree
end Helmholtz.Main
end
