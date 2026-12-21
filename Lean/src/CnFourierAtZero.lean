import CnTwoEnvelopes

/-!
Proposition 3.3, lines 679–728. Interpolate the actual bilinear entire
function. Every real frequency uses the same two media and the measured
pattern F. Choose the oversampling factor before all problem instances.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison

open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae volumeFactor ball_norm)

open Helmholtz.Paper.SmoothRows Helmholtz.Concentration.LocalResolvent

open Helmholtz.Optimality.AngularParity.Disk (ballOne ball_meas)
open Helmholtz.Optimality.AngularParity.Disk.Wide (unitDisk unit_ae unit_inverse inverse_product)

open Helmholtz.Concentration (hat)
open Helmholtz.Concentration.Shortening.Rounding.Trace (powerEnergy power_nn Sobolev)

open Helmholtz.Direct.Interpolation
open Helmholtz.Radial.SignedGraf (Recurrence)


variable {A : Set Medium} {H : Profile}
variable {K₀ α B C D T L c : ℝ}

theorem at_zero (h : Nicholson H) (d : Relations H) (hl : Lippmann H)
    (hc : DirectLocal) (hs : OutgoingHankel H) (ho : ExteriorModes H) (hP : CircleParseval)
    (hdiv : RootDivision) (hmax : DiskMaximum) (haxis : AxisContinuity)
    (hα : 0 < α) (hα' : α < 1) (hK₀ : 0 < K₀)
    (hC : 0 < C) (had : DualConstant C) (hD : 0 ≤ D) (hT : 0 ≤ T)
    (hL : 0 < L) (hc' : 0 < c) (hA : ∀ n ∈ A, OriginalMedium n)
    (hb : ∀ n ∈ A, ∀ x, |n x-1| ≤ B) (he : SolvesEntire A D T)
    (ht : ∀ F, allTrials A F α K₀ D L c) :
    ∃ P W : ℝ, 0 < P ∧ 0 < W ∧ ∀ F : Forward, PhysicalMap A F →
    ∀ K : ℝ, K₀ ≤ K → ∀ N : ℕ, graphThreshold (circleScale T)*K ≤ (N:ℝ) →
    ∀ n ∈ A, ∀ m ∈ A, ∀ ξ : Plane,
      ‖hat (contrast n m) ξ‖ ≤ P*Real.exp (7*‖ξ‖)*
        (Real.exp (W*penalty K N)*deltaE F n m α K + Real.exp (-(N:ℝ))*negative n m) := by
  let a := α*K₀
  let q := envelopeCost a C D L c
  have ha : 0 < a := mul_pos hα hK₀
  have hq : 0 < q := envelopeCost_pos ha hL
  obtain ⟨W,hW,hw⟩ := continuous_band hdiv hmax (C := circleScale T) hα hα'
    (by positivity : 0 ≤ 2*L) (by positivity : 0 < c/2)
  refine ⟨q*(1+volumeFactor 7^2)/π,W,by positivity,hW,?_⟩
  intro F hF K hK N hN n hn m hm ξ
  have hK' := hK₀.trans_le hK
  have hn' := hA _ hn
  have hm' := hA _ hm
  obtain ⟨U,V,hu,hv⟩ := choose_pair he hn hm ξ
  let p := diskNorm 7 (harmonicLeft ξ)*diskNorm 7 (harmonicRight ξ)
  have hp : 0 ≤ p := mul_nonneg (disk_nonneg _ _) (disk_nonneg _ _)
  have hy := negative_nn n m
  have hi := error_integrable hF haxis hA hn hm (mul_pos hα hK') K
  have hh := hw K hK' N hN (q*p) (negative n m) (mul_nonneg hq.le hp) hy
    (error F n m) (error_nn _ _ _) hi (scalar n m U V)
    (scalar_entire hn' hm' (hb _ hn) (hb _ hm) hu hv)
  have ht₁ (z : ℂ) (hz : ‖z‖ = (N:ℝ)) :
      ‖scalar n m U V z‖ ≤ q*p*Real.exp (circleScale T*N)*negative n m := by
    have hg := circle_growth hn' hm' hC had hT hu hv z
    rw [hz] at hg
    exact hg.trans (envelope_complex hp (Real.exp_pos _).le hy)
  have ht₂ := (ht F).measured h d hl hc hs ho hP hα hK₀ hC had hD hL hc'
    hA hF hn hm hu hv hK
  have hu₀ := hh ht₁ (fun M hM hm' k hk ↦
    (ht₂ M hM hm' k hk).trans (envelope_real hp (Real.exp_pos _).le
      (error_nn _ _ _ _) (Real.exp_pos _).le hy))
  rw [scalar_initial hn' hm' hu hv,mul_assoc (2:ℝ)] at hu₀
  exact remove_initial hq (initial_product ξ)
    (mul_nonneg (Real.exp_pos _).le (deltaE_nn F n m hα' hK'))
    (mul_nonneg (Real.exp_pos _).le hy) hu₀

#print axioms at_zero

end Helmholtz.Direct.Comparison
end
