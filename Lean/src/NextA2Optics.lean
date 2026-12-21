import NextA2Vertical
import HourDOptics

/-! Appendix A. Supply the full analytic normalization from proofs
and retain only the geometric inputs and the composition theorem. -/
noncomputable section
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Concentration.Shortening.Rounding.Trace
open Helmholtz.Concentration.Shortening.Rounding.Evolution
open Helmholtz.WaveWindow.Control
namespace Helmholtz.HourD

structure CoreOptics : Prop where
  peano : LinearPeano
  shortening : SurfaceTheorem
  tube : SignedCollar
  composition : SmoothComposition

theorem CoreOptics.expand (o : CoreOptics) : OpticalFacts where
  peano := o.peano
  shortening := o.shortening
  tube := o.tube
  inversion := inversion_rule
  plancherel := plancherel_rule
  partialFourier := partial_rule
  derivative := differentiation_rule
  convolution := convolution_rule
  mollifier := mollifier_rule
  embedding := bounded_embedding
  composition := o.composition

end Helmholtz.HourD
end
