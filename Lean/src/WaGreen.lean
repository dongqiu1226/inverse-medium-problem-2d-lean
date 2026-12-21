import WaDivergence

/-! Lemma 2.2. External inputs are fixed-domain elliptic regularity and two
Green identities. They have no estimates on the resolvent, no sign,
no convexity, no nontrapping hypothesis and no family of coefficients. -/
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

structure OutgoingDisk (m : Coef) (u F : Field) (k S : ℝ) : Prop where
  positive : 0 < k
  radius : 3/2 < S
  smooth : ContDiff ℝ 1 m
  lower : ∀ x, 0 < m x
  flat : flatOutside m (3/2)
  continuousU : Continuous u
  squareF : MemLp F 2 volume
  compactF : tsupport F ⊆ Metric.closedBall (0:Node) S
  weak : rawForced k m u F
  outgoing : radiates (1/k) u

def FreeRegularity : Prop := ∀ (m : Coef) (u F : Field) (k S R : ℝ),
  OutgoingDisk m u F k S → S < R → FreeExterior u k R

def FluxGreen : Prop := ∀ (m : Coef) (u F : Field) (k S R : ℝ),
  OutgoingDisk m u F k S → S < R →
  IntegrableOn (fun x ↦ momentum (u x) (F x)) (ball R) ∧
    (∫ x in ball R, momentum (u x) (F x)) = flux u R

def RadialTrace (f α : Coef) (R L : ℝ) :=
  ∀ x : Node, ‖x‖ = R →
    (∀ v : Node, fderiv ℝ f x v = L*inner ℝ x v) ∧ α x = L/2

def Gradients (u : Field) (R : ℝ) (A B : Node → Node) :=
  ∀ i : Fin 2, WeakPartial R i u
    (fun x ↦ ((A x i : ℝ) : ℂ) + Complex.I*((B x i : ℝ) : ℂ))

def RellichGreen : Prop := ∀ (m : Coef) (u F : Field) (k S R : ℝ),
  OutgoingDisk m u F k S → S < R →
  ∀ (f α : Coef) (L : ℝ), ContDiff ℝ ∞ f → ContDiff ℝ 1 α → RadialTrace f α R L →
  ∃ A B : Node → Node, Gradients u R A B ∧
    IntegrableOn (fun x ↦ poisson m f α k x (A x) (B x) (u x) (F x)) (ball R) ∧
    (∫ x in ball R, poisson m f α k x (A x) (B x) (u x) (F x)) = L*boundary k u R

structure ClassicalGreen : Prop where
  regular : FreeRegularity
  flux : FluxGreen
  rellich : RellichGreen
  annulus : FreeAnnulus
  expansion : FarExpansion

def signedDensity (m f α : Coef) (u F : Field) (A B : Node → Node)
    (k R L : ℝ) (x : Node) :=
  density m f α k x (A x) (B x) (u x) (F x) - 2*L*R*k*momentum (u x) (F x)

theorem signed_nonpositive (hG : ClassicalGreen) {m f α : Coef} {u F : Field}
    {k S R L : ℝ} (h : OutgoingDisk m u F k S) (hr : S < R)
    (hf : ContDiff ℝ ∞ f) (ha : ContDiff ℝ 1 α) (ht : RadialTrace f α R L) (hL : 0 ≤ L) :
    ∃ A B : Node → Node, Gradients u R A B ∧
      IntegrableOn (signedDensity m f α u F A B k R L) (ball R) ∧
      (∫ x in ball R, signedDensity m f α u F A B k R L x) ≤ 0 := by
  obtain ⟨A,B,hd,hi,he⟩ := hG.rellich m u F k S R h hr f α L hf ha ht
  obtain ⟨hi',he'⟩ := hG.flux m u F k S R h hr
  have hs := radiation_sign hG.annulus hG.expansion (hG.regular m u F k S R h hr) h.outgoing
  have hx := fun x ↦ density_identity m f α k x (A x) (B x) (u x) (F x) (h.lower x)
  simp_rw [hx] at hi he
  refine ⟨A,B,hd,hi.sub (hi'.const_mul (2*L*R*k)),?_⟩
  unfold signedDensity
  rw [integral_sub hi (hi'.const_mul (2*L*R*k)),integral_const_mul,he,he']
  linarith [mul_le_mul_of_nonneg_left hs hL]

#print axioms signed_nonpositive
end Helmholtz.WaveWindow.Control
end
