import WaRellichCost
import CnGeodesicTheorem
import CnEntireInput

/-! Lemma 2.2, source lines 446–480. Signed densities for the real and
imaginary gradients. The outgoing flux is treated separately from the
bulk identity, so neither sign is hidden in a PDE bound. -/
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

abbrev Node := Helmholtz.Direct.Cut.Plane
abbrev Coef := Helmholtz.Direct.Cut.Medium
abbrev Ltwo := Helmholtz.Direct.Cut.Space

def traceHess (f : Coef) (x : Node) :=
  ∑ i : Fin 2, fderiv ℝ (fderiv ℝ f) x (basisVec i) (basisVec i)

def drift (m f : Coef) (x v : Node) := fderiv ℝ f x v / m x

def weight (m f γ : Coef) : Coef := fun x ↦ (traceHess f x / m x - γ x)/2

def CurvatureFloor (m f γ : Coef) (R : ℝ) :=
  ∀ x : Node, ‖x‖ ≤ R → ∀ y : Node, γ x*(m x*‖y‖^2) ≤ metricHessian m f x y

def kinetic (m f α : Coef) (x v : Node) :=
  2/m x*metricHessian m f x v + (2*α x - traceHess f x/m x)*‖v‖^2

def potential (m f α : Coef) (x : Node) := traceHess f x - 2*α x*m x

def momentum (u F : ℂ) := u.im*F.re - u.re*F.im

def mix (α : Coef) (x v : Node) (r : ℝ) := r*fderiv ℝ α x v

def pairing (m f α : Coef) (x v : Node) (u F : ℝ) :=
  F*(drift m f x v + α x*u)

def density (m f α : Coef) (k : ℝ) (x A B : Node) (u F : ℂ) :=
  kinetic m f α x A + kinetic m f α x B +
    potential m f α x*(k*‖u‖)^2 +
    2*(mix α x A u.re + mix α x B u.im) -
    2*(pairing m f α x A u.re F.re + pairing m f α x B u.im F.im)

structure CoefficientCost (m f α : Coef) (R L M : ℝ) : Prop where
  trace : 2*L*R ≤ M
  drift : ∀ x : Node, ‖x‖ ≤ R → ∀ v : Node, |Control.drift m f x v| ≤ M*‖v‖
  weight : ∀ x : Node, ‖x‖ ≤ R → |α x| ≤ M
  mixing : ∀ x : Node, ‖x‖ ≤ R → ∀ v : Node, |fderiv ℝ α x v| ≤ M*‖v‖

variable {m f γ : Coef} {R L M a c d k : ℝ}

theorem kinetic_pos (hp : ∀ x, 0 < m x) (hv : CurvatureFloor m f γ R)
    {x : Node} (hd : d ≤ γ x) (hx : ‖x‖ ≤ R) (v : Node) :
    d*‖v‖^2 ≤ kinetic m f (weight m f γ) x v := by
  have hm := hp x
  calc
    _ ≤ γ x*‖v‖^2 := mul_le_mul_of_nonneg_right hd (sq_nonneg _)
    _ = 2/m x*(γ x*(m x*‖v‖^2)) +
        (2*weight m f γ x - traceHess f x/m x)*‖v‖^2 := by
      unfold weight
      field_simp
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hv x hx v) (by positivity)) le_rfl

theorem potential_pos (ha : 0 < a) (hp : ∀ x, a ≤ m x)
    (x : Node) (hc : 0 < γ x) (hd : d ≤ γ x*a) :
    d ≤ potential m f (weight m f γ) x := by
  have hm := ha.trans_le (hp x)
  calc
    _ ≤ γ x*m x := hd.trans (mul_le_mul_of_nonneg_left (hp x) hc.le)
    _ = _ := by
      unfold potential weight
      field_simp
      ring

#print axioms kinetic_pos
#print axioms potential_pos
end Helmholtz.WaveWindow.Control
end
