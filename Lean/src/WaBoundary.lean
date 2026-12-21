import WaCoercivity

/-! Lemma 2.2. The radiation term is normalized with arclength r dθ.
The two real components of the current use the outgoing sign +ik. -/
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
open scoped Real

def normalAt (θ : ℝ) : Node :=
  Real.cos θ • basisVec 0 + Real.sin θ • basisVec 1

def tangentAt (θ : ℝ) : Node :=
  -Real.sin θ • basisVec 0 + Real.cos θ • basisVec 1

def atCircle (u : Field) (r θ : ℝ) := u (r • normalAt θ)
def dr (u : Field) (r θ : ℝ) := fderiv ℝ u (r • normalAt θ) (normalAt θ)
def dt (u : Field) (r θ : ℝ) := fderiv ℝ u (r • normalAt θ) (tangentAt θ)

def outgoingError (k : ℝ) (u p : ℂ) := p-Complex.I*(k:ℂ)*u
def current (u p : ℂ) := (conj u * p).im
def realTrace (u p : ℂ) := (conj u * p).re

def sphereForm (k r : ℝ) (u p q : ℂ) :=
  r^2*(‖p‖^2-‖q‖^2+(k*‖u‖)^2) + r*realTrace u p

def sphereTrace (k : ℝ) (u : Field) (r θ : ℝ) :=
  sphereForm k r (atCircle u r θ) (dr u r θ) (dt u r θ)

def sphereFlux (u : Field) (r θ : ℝ) :=
  r * current (atCircle u r θ) (dr u r θ)

def sphereEnergy (k : ℝ) (u : Field) (r θ : ℝ) :=
  r*(‖dr u r θ‖^2+‖dt u r θ‖^2+(k*‖atCircle u r θ‖)^2)

def boundary (k : ℝ) (u : Field) (r : ℝ) :=
  ∫ θ in 0..2*π, sphereTrace k u r θ

def flux (u : Field) (r : ℝ) := ∫ θ in 0..2*π, sphereFlux u r θ
def sphereMass (k : ℝ) (u : Field) (r : ℝ) := ∫ θ in 0..2*π, sphereEnergy k u r θ

def morawetz (k : ℝ) (u : Field) (r : ℝ) :=
  boundary k u r - 2*k*r*flux u r

theorem error_expansion (k : ℝ) (u p : ℂ) :
    ‖outgoingError k u p‖^2 = ‖p‖^2+(k*‖u‖)^2 - 2*k*current u p := by
  simp only [outgoingError,current,mul_pow,Complex.sq_norm,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.conj_re,
    Complex.conj_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem error_trace (k : ℝ) (u p : ℂ) :
    realTrace u p = realTrace u (outgoingError k u p) := by
  simp only [realTrace,outgoingError,Complex.mul_re,Complex.mul_im,
    Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem sphere_completion (k r : ℝ) (u p q : ℂ) :
    sphereForm k r u p q - 2*k*r*(r*current u p) =
      r^2*(‖outgoingError k u p‖^2-‖q‖^2) +
        r*realTrace u (outgoingError k u p) := by
  rw [sphereForm,error_expansion,← error_trace]
  ring

#print axioms error_expansion
#print axioms error_trace
#print axioms sphere_completion
end Helmholtz.WaveWindow.Control
end
