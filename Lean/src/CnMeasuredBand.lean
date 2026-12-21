import CnHalfRate

/-!
Proposition 3.3, lines 697–704. Replace both factors by the trial densities
of Lemma 3.2. Bound the resulting bilinear term by the measured far-field
error for the same pair. Normalize physical arclength only in synthesis.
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

open Helmholtz.Optimality.AngularParity (farConstant)
open Helmholtz.Optimality.AngularParity.Disk
  (normalizedRadial hankelLead scaledGreen farGreen green)
open Helmholtz.Optimality.AngularParity.Disk.Wide (unit_green)


def MeasuredCost (a L : ℝ) := dataCost a * L^2

def TrialAt (U : TotalField) (w : Field) (Y K L c : ℝ) (N : ℕ) :=
  ∃ g : CircleL2, ‖g‖ ≤ L*Real.exp (L*penalty K N)*Y ∧
    Htwo (17/16) (w-synthesisValue U g) (L*Real.exp (-c*(N:ℝ))*Y)

variable {H : Profile} {F : Forward} {n m : Medium} {k a K L c D A : ℝ}
variable {N : ℕ} {U V : TotalField} {u v : Field}

theorem error_nn (F : Forward) (n m : Medium) (k : ℝ) : 0 ≤ error F n m k :=
  Real.sqrt_nonneg _

theorem density_factor (ha : 0 < a) (hL : 0 < L) {g f : CircleL2}
    {X Y E : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (he : 0 ≤ E)
    (hg : ‖g‖ ≤ L*Real.exp (L*penalty K N)*X)
    (hf : ‖f‖ ≤ L*Real.exp (L*penalty K N)*Y) :
    dataCost a*E*(‖g‖*‖f‖) ≤
      X*Y*(MeasuredCost a L*Real.exp (2*L*penalty K N)*E) := by
  have hp := dataCost_pos ha
  apply (mul_le_mul_of_nonneg_left (mul_le_mul hg hf (norm_nonneg _) (by positivity))
    (mul_nonneg hp.le he)).trans_eq
  rw [MeasuredCost,show 2*L*penalty K N = L*penalty K N+L*penalty K N by ring,Real.exp_add]
  ring

theorem band_from_trials (h : Nicholson H) (d : Relations H) (hl : Lippmann H)
    (hasym : OutgoingHankel H) (ho : ExteriorModes H) (hP : CircleParseval)
    (ha : 0 < a) (hk : a ≤ k) (hN : 16*k ≤ (N:ℝ))
    (hA : 0 < A) (had : DualConstant A) (hD : 0 ≤ D) (hL : 0 < L) (hc : 0 < c)
    (hn : OriginalMedium n) (hm : OriginalMedium m)
    (hu : Observes F n k U) (hv : Observes F m k V)
    {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (h₁ : Htwo 6 u (D*(1+k)^3*X)) (h₂ : Htwo 6 v (D*(1+k)^3*Y))
    (h₃ : TrialAt U u X K L c N) (h₄ : TrialAt V v Y K L c N) :
    ‖pair n m u v‖ ≤ X*Y*
      (MeasuredCost a L * Real.exp (2*L*penalty K N)*error F n m k +
        replacingCost A L D c * Real.exp (-(c/2)*(N:ℝ))*negative n m) := by
  obtain ⟨g,hg,he⟩ := h₃
  obtain ⟨f,hf,ht⟩ := h₄
  have hr : (17:ℝ)/16 ≤ 6 := by norm_num
  have hh := replacement had hn hm (h₁.restrict hr) (h₂.restrict hr)
    (synthesis_cont hu.1 g) (synthesis_cont hv.1 f) he ht
  have h₀ := (measured_pairing h d hl hasym ho hP ha hk hn hm hu hv g f).trans
    (density_factor ha hL hx hy (error_nn _ _ _ _) hg hf)
  apply hh.trans
  rw [mul_add (X*Y)]
  exact add_le_add h₀
    (residual_factor (ha.trans_le hk) hc hN hA hL hD hx hy (negative_nn n m))

#print axioms error_nn
#print axioms density_factor
#print axioms band_from_trials

end Helmholtz.Direct.Comparison
end
