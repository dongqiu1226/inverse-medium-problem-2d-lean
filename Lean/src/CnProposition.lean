import CnAbsorbBall
import CnFourierAtZero

/-!
Proposition 3.3, lines 671–731. Put together the two actual complex
solutions, the angular approximants, the measured integral over a continuous
window, and the Sobolev ball. The constants are fixed before F,K,N,n,m.
The resolvent and entire estimates are the precise earlier lemmas.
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


variable {H : Profile} {A : Set Medium} {R : Medium → ℝ → Resolvent}
variable {K₀ α B D T : ℝ}

theorem proposition_3_3 (h : Nicholson H) (d : Relations H) (hr : Recurrence H)
    (hg : GrafFormula H) (hG : FreeGreen H) (hP : Herglotz) (hp : PoissonInteriorL2)
    (hl : Lippmann H) (hc : DirectLocal) (hs : OutgoingHankel H) (ho : ExteriorModes H)
    (hpa : CircleParseval) (hdiv : RootDivision) (hmax : DiskMaximum)
    (haxis : AxisContinuity) (hex : DiskExtension) (hpl : L1Plancherel)
    (hi : PlaneInversion) (hpair : PlanePlancherel) (halg : DiskAlgebra)
    (hα : 0 < α) (hα' : α < 1) (hK₀ : 0 < K₀) (hB : 0 ≤ B)
    (hA : ∀ n ∈ A, OriginalMedium n) (hb : ∀ n ∈ A, ∀ x, |n x-1| ≤ B)
    (hR : ∀ n ∈ A, ∀ k : ℝ, 0 < k → cutResolvent (R n k) n k 7 7)
    (hcut : ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 ≤ C ∧ ResolventBound A R a C)
    (hD : 0 < D) (hT : 0 < T) (he : SolvesEntire A D T) :
    ∃ C₀ C c : ℝ, 0 < C₀ ∧ 0 < C ∧ 0 < c ∧ ∀ F : Forward, PhysicalMap A F →
    ∀ K : ℝ, K₀ ≤ K → ∀ N : ℕ, C₀*K ≤ (N:ℝ) → ∀ n ∈ A, ∀ m ∈ A,
      X n m (1/2) (c*N) ≤ C*(Real.exp (C*penalty K N)*deltaE F n m α K +
        Real.exp (-c*(N:ℝ))*negative n m) := by
  obtain ⟨C,hC,hc'⟩ := hcut _ (mul_pos hα hK₀)
  obtain ⟨L,c,hL,hc₁,ht⟩ := trial_window h d hr hg hG hP hp hl hc hα hα' hK₀
    hB hC hD.le hA hb hR hc'
  have hext := compact_extension hex hpl hi
  obtain ⟨J,hJ,hj⟩ := dual_pairing hpair halg hext (by norm_num : (1:ℝ) < 17/16)
  obtain ⟨P,W,hP',hW,hw⟩ := at_zero h d hl hc hs ho hpa hdiv hmax haxis
    hα hα' hK₀ hJ hj hD.le hT.le hL hc₁ hA hb he ht
  have hp₀ : 0 < graphThreshold (circleScale T) :=
    lt_of_lt_of_le (by norm_num) (threshold_ge _)
  refine ⟨graphThreshold (circleScale T),ballCost P W,ballRate,hp₀,
    ballCost_pos hP' hW,ballRate_pos,?_⟩
  intro F hF K hK N hN n hn m hm
  have hK' := hK₀.trans_le hK
  have hx := deltaE_nn F n m hα' hK'
  have hy := negative_nn n m
  have hN' : 0 < (N:ℝ) := (mul_pos hp₀ hK').trans_le hN
  have hR' := mul_pos ballRate_pos hN'
  have hh : ballRate*(N:ℝ) ≤ (N:ℝ) := by unfold ballRate; linarith
  have hz (ξ : Plane) (hξ : ‖ξ‖ ≤ ballRate*N) :
      ‖hat (contrast n m) ξ‖ ≤ P*Real.exp ((N:ℝ)/4)*
      (Real.exp (W*penalty K N)*deltaE F n m α K + Real.exp (-(N:ℝ))*negative n m) := by
    apply (hw _ hF K hK N hN n hn m hm ξ).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hP'.le
    unfold ballRate at hξ
    linarith
  exact (ball_bound_from_pointwise hR' hh (by positivity) hz).trans
    (amplify hK' hP' hW hx hy)

#print axioms proposition_3_3

end Helmholtz.Direct.Comparison
end
