import WaBoundary

/-! Lemma 2.2. Two independent classical inputs in the constant-coefficient
exterior. Annulus integration is the Green identity with the multiplier
x·∇+1/2. The far-field constants may depend arbitrarily on this solution. -/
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
variable {u : Field} {k R r : ℝ}

def FreeExterior (u : Field) (k R : ℝ) : Prop :=
  0 < k ∧ 0 < R ∧ Continuous u ∧
  ∀ x : Node, R ≤ ‖x‖ →
    ContDiffAt ℝ ∞ u x ∧
    Helmholtz.Concentration.LocalResolvent.lap u x + (k:ℂ)^2*u x = 0

structure AnnularFormula (u : Field) (k R : ℝ) : Prop where
  regular : ∀ r : ℝ, R ≤ r → Continuous (sphereTrace k u r) ∧
    Continuous (sphereFlux u r) ∧ Continuous (sphereEnergy k u r)
  surface : ContinuousOn (sphereMass k u) (Ici R)
  conserved : ∀ r : ℝ, R ≤ r → flux u r = flux u R
  radial : ∀ r : ℝ, R ≤ r →
    boundary k u r - boundary k u R = ∫ t in R..r, sphereMass k u t

def FreeAnnulus : Prop := ∀ (u : Field) (k R : ℝ),
  FreeExterior u k R → AnnularFormula u k R

def FarExpansion : Prop := ∀ (u : Field) (k R : ℝ),
  FreeExterior u k R → radiates (1/k) u →
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ r : ℝ in atTop, ∀ θ : ℝ,
    r*‖atCircle u r θ‖^2 ≤ A ∧
    r^3*‖outgoingError k (atCircle u r θ) (dr u r θ)‖^2 ≤ A

theorem flux_mass_point (hr : 0 < r) (k : ℝ) (u : Field) (θ : ℝ) :
    2*k*sphereFlux u r θ ≤ sphereEnergy k u r θ := by
  let w := atCircle u r θ
  let p := dr u r θ
  have h := sq_nonneg ‖outgoingError k w p‖
  rw [error_expansion] at h
  unfold sphereEnergy sphereFlux
  have he := mul_le_mul_of_nonneg_left (add_nonneg h (sq_nonneg ‖dt u r θ‖)) hr.le
  dsimp [w,p] at he
  linarith

theorem flux_mass (hR : 0 < R) (h : AnnularFormula u k R) (hr : R ≤ r) :
    2*k*flux u R ≤ sphereMass k u r := by
  obtain ⟨_,hf,he⟩ := h.regular r hr
  rw [← h.conserved r hr,flux,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono (by positivity)
    ((continuous_const.mul hf).intervalIntegrable _ _) (he.intervalIntegrable _ _)
    (fun θ ↦ flux_mass_point (hR.trans_le hr) k u θ)

theorem ml_radial (hR : 0 < R) (h : AnnularFormula u k R) (hr : R ≤ r) :
    morawetz k u R ≤ morawetz k u r := by
  have hi : IntervalIntegrable (sphereMass k u) volume R r := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hr]
    exact h.surface.mono (fun _ ht ↦ ht.1)
  have hm := intervalIntegral.integral_mono_on hr
    (intervalIntegrable_const (c:=2*k*flux u R)) hi
    (fun t ht ↦ flux_mass hR h ht.1)
  rw [intervalIntegral.integral_const,smul_eq_mul,← h.radial r hr] at hm
  unfold morawetz
  rw [h.conserved r hr]
  linarith

#print axioms flux_mass_point
#print axioms flux_mass
#print axioms ml_radial
end Helmholtz.WaveWindow.Control
end
