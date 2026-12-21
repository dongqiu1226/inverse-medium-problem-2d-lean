import WaDiskSquare

/-! Lemma 2.2. Integrate the physical coercivity estimate and use the signed
exterior term. Constants do not depend on the incoming datum. -/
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

theorem signed_to_disk {g : Node → ℝ} {u F : Field} {k R d C : ℝ}
    (hd : 0 < d) (hc : 0 ≤ C) (hu : Continuous u) (hf : MemLp F 2 volume)
    (hi : IntegrableOn g (ball R)) (hg : (∫ x in ball R, g x) ≤ 0)
    (hb : ∀ x : Node, ‖x‖ ≤ R → d/2*((k*‖u x‖)^2-(C*‖F x‖)^2) ≤ g x) :
    k*diskNorm R u ≤ C*diskNorm R F := by
  have h₁ : IntegrableOn (fun x ↦ ‖u x‖^2) (ball R) := (disk_mem R hu).norm.integrable_sq
  have h₂ : IntegrableOn (fun x ↦ ‖F x‖^2) (ball R) := hf.norm.integrable_sq.integrableOn
  have hm : (∫ x in ball R, d/2*(k^2*‖u x‖^2-C^2*‖F x‖^2)) ≤ 0 := by
    apply le_trans _ hg
    apply setIntegral_mono_on (((h₁.const_mul (k^2)).sub
      (h₂.const_mul (C^2))).const_mul (d/2)) hi Metric.isOpen_ball.measurableSet
    intro x hx
    simpa only [mul_pow,Pi.sub_apply] using! hb x (mem_ball.mp hx).le
  rw [integral_const_mul,integral_sub (h₁.const_mul (k^2)) (h₂.const_mul (C^2)),
    integral_const_mul,integral_const_mul,← disk_square R u,← disk_square R F] at hm
  have hs := nonpos_of_mul_nonpos_right hm (by positivity : 0 < d/2)
  have hcn : 0 ≤ C*diskNorm R F := mul_nonneg hc (Real.sqrt_nonneg _)
  nlinarith

structure Multiplier (m f γ : Coef) (a c R L M : ℝ) : Prop where
  positive : 0 < a
  floor : 0 < c
  surface : 0 ≤ L
  cost : 0 ≤ M
  lower : ∀ x, a ≤ m x
  cut : ∀ x, c ≤ γ x
  potential : ContDiff ℝ ∞ f
  correction : ContDiff ℝ 1 (weight m f γ)
  radial : RadialTrace f (weight m f γ) R L
  convex : CurvatureFloor m f γ R
  bounded : CoefficientCost m f (weight m f γ) R L M

theorem high_disk (hG : ClassicalGreen) {m f γ : Coef} {u F : Field}
    {k S R a c L M : ℝ} (h : OutgoingDisk m u F k S) (hr : S < R)
    (hX : Multiplier m f γ a c R L M) (hk : threshold (coercive a c) M ≤ k) :
    k*diskNorm R u ≤ resolventFactor (coercive a c) M*diskNorm R F := by
  obtain ⟨A,B,_,hi,hb⟩ := signed_nonpositive hG h hr
    hX.potential hX.correction hX.radial hX.surface
  have hd := positive_floor hX.positive hX.floor
  have hc : 0 ≤ resolventFactor (coercive a c) M :=
    div_nonneg (mul_nonneg (by norm_num) hX.cost) hd.le
  apply signed_to_disk hd hc h.continuousU h.squareF hi hb
  intro x hx
  exact bulk_lower hX.positive hX.floor hX.lower hX.cut hX.convex hX.bounded
    hx (by linarith [h.radius]) hX.surface hk (u x) (F x) (A x) (B x)

#print axioms signed_to_disk
#print axioms high_disk
end Helmholtz.WaveWindow.Control
end
