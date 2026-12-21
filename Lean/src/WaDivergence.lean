import WaRadiation

/-! Lemma 2.2. Ordinary Euclidean Rellich terms with X=∇f/m. Deriving their
metric form isolates the only coefficient derivatives that enter the proof. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate RealInnerProductSpace
namespace Helmholtz.WaveWindow.Control

open Helmholtz.Direct.Cut (Resolvent Synthesis ResolventBound SynthesisBound)
open Helmholtz.Paper.SmoothRows (rawForced cutResolvent agreesOn)
open Helmholtz.Concentration Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding.Coarse Helmholtz.Concentration.Virial
open Helmholtz.Concentration.LocalResolvent (radiates)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae)
open Helmholtz.Direct.Comparison (Field diskNorm disk_extension WeakPartial)

def divergence (m f : Coef) (x : Node) :=
  traceHess f x/m x - fderiv ℝ f x (force m x)/m x

def directional (m f : Coef) (x v : Node) :=
  fderiv ℝ (fderiv ℝ f) x v v/m x -
    fderiv ℝ f x v*fderiv ℝ m x v/(m x)^2

def euclidean (m f α : Coef) (x v : Node) :=
  2*directional m f x v + (2*α x-divergence m f x)*‖v‖^2

def poisson (m f α : Coef) (k : ℝ) (x A B : Node) (u F : ℂ) :=
  euclidean m f α x A + euclidean m f α x B +
    (traceHess f x-2*α x*m x)*(k*‖u‖)^2 +
    2*(mix α x A u.re + mix α x B u.im) -
    2*(pairing m f α x A u.re F.re + pairing m f α x B u.im F.im)

theorem kinetic_identity (m f α : Coef) (x v : Node) (h : 0 < m x) :
    euclidean m f α x v = kinetic m f α x v := by
  unfold euclidean directional divergence kinetic metricHessian
  field_simp
  ring

theorem density_identity (m f α : Coef) (k : ℝ) (x A B : Node)
    (u F : ℂ) (h : 0 < m x) :
    poisson m f α k x A B u F = density m f α k x A B u F := by
  unfold poisson density potential
  rw [kinetic_identity m f α x A h,kinetic_identity m f α x B h]

#print axioms kinetic_identity
#print axioms density_identity
end Helmholtz.WaveWindow.Control
end
