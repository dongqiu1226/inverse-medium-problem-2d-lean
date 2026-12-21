import WaExterior

/-! Lemma 2.2. Derive the outgoing Morawetz–Ludwig sign. The proof needs no
uniform expansion over media or wavenumbers, and uses no tangential decay. -/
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

theorem trace_abs (u p : ℂ) : realTrace u p ≤ ‖u‖*‖p‖ := by
  have h := (le_abs_self _).trans (Complex.abs_re_le_norm (conj u*p))
  simpa only [realTrace,norm_mul,Complex.norm_conj] using h

theorem radial_remainder {A : ℝ} {u e : ℂ} (hr : 0 < r)
    (hu : r*‖u‖^2 ≤ A) (he : r^3*‖e‖^2 ≤ A) :
    r^2*realTrace u e ≤ A := by
  have h := mul_le_mul_of_nonneg_left (trace_abs u e) (sq_nonneg r)
  have h' := mul_nonneg hr.le (sq_nonneg (‖u‖-r*‖e‖))
  linarith

theorem ml_far_point {A : ℝ} (hr : 0 < r) (θ : ℝ)
    (hu : r*‖atCircle u r θ‖^2 ≤ A)
    (he : r^3*‖outgoingError k (atCircle u r θ) (dr u r θ)‖^2 ≤ A) :
    r*(sphereTrace k u r θ - 2*k*r*sphereFlux u r θ) ≤ 2*A := by
  rw [sphereTrace,sphereFlux,sphere_completion]
  have ht := radial_remainder hr hu he
  have hq := mul_nonneg (by positivity : 0 ≤ r^3) (sq_nonneg ‖dt u r θ‖)
  linarith

theorem ml_far (hR : 0 < R) (h : AnnularFormula u k R) (hr : R ≤ r)
    {A : ℝ} (ha : ∀ θ : ℝ, r*‖atCircle u r θ‖^2 ≤ A ∧
      r^3*‖outgoingError k (atCircle u r θ) (dr u r θ)‖^2 ≤ A) :
    r*morawetz k u r ≤ 2*π*(2*A) := by
  obtain ⟨ht,hf,_⟩ := h.regular r hr
  have hi : Continuous (fun θ ↦ sphereTrace k u r θ - 2*k*r*sphereFlux u r θ) :=
    ht.sub (continuous_const.mul hf)
  unfold morawetz boundary flux
  rw [← intervalIntegral.integral_const_mul (2*k*r),
    ← intervalIntegral.integral_sub (ht.intervalIntegrable _ _)
      ((show Continuous (fun θ => 2*k*r*sphereFlux u r θ) from continuous_const.mul hf).intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul r]
  have h₁ := intervalIntegral.integral_mono
    (show (0:ℝ) ≤ 2*π by positivity)
    (((show Continuous (fun _ : ℝ ↦ r) from continuous_const).mul hi).intervalIntegrable _ _)
    (intervalIntegrable_const (μ := volume) (c:=2*A))
    (fun θ ↦ ml_far_point (hR.trans_le hr) θ (ha θ).1 (ha θ).2)
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] using! h₁

theorem radiation_sign (hg : FreeAnnulus) (he : FarExpansion)
    (hu : FreeExterior u k R) (hr : radiates (1/k) u) :
    boundary k u R ≤ 2*k*R*flux u R := by
  have hR := hu.2.1
  have h := hg u k R hu
  obtain ⟨A,_,ha⟩ := he u k R hu hr
  apply sub_nonpos.mp
  change morawetz k u R ≤ 0
  by_contra! hm
  obtain ⟨r,h₁,h₂,h₃⟩ :=
    (ha.and ((eventually_ge_atTop R).and
      (eventually_gt_atTop (2*π*(2*A)/morawetz k u R)))).exists
  have h₄ := mul_le_mul_of_nonneg_left (ml_radial hR h h₂) (hR.trans_le h₂).le
  exact (not_lt_of_ge (h₄.trans (ml_far hR h h₂ h₁))) ((div_lt_iff₀ hm).mp h₃)

#print axioms trace_abs
#print axioms radial_remainder
#print axioms ml_far_point
#print axioms ml_far
#print axioms radiation_sign
end Helmholtz.WaveWindow.Control
end
