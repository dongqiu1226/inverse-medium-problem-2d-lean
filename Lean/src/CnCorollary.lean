import CnMeanDecay
import CnProposition

/-!
Corollary 3.1, lines 733–745. Apply the actual proposition, with its
concrete negative half norm and measured error. The ratio threshold and
both exponential rates precede the choices of media, K and δ. In particular
the bound covers arbitrarily small δ and real, nonintegral Q.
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

theorem corollary_3_1 (h : Nicholson H) (d : Relations H) (hr : Recurrence H)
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
    ∃ J C c c' : ℝ, 1 < J ∧ 0 < C ∧ 0 < c ∧ 0 < c' ∧
    ∀ F : Forward, PhysicalMap A F → ∀ K : ℝ, K₀ ≤ K →
    ∀ n ∈ A, ∀ m ∈ A, ∀ δ : ℝ, 0 < δ → deltaE F n m α K ≤ δ →
      J*K ≤ Q K (logError δ) →
      X n m (1/2) (2*c*Q K (logError δ)) ≤ C*Real.exp (-c'*Q K (logError δ)) := by
  obtain ⟨C₀,C,c,h₀,hC,hc',hh⟩ := proposition_3_3 h d hr hg hG hP hp hl hc hs ho
    hpa hdiv hmax haxis hex hpl hi hpair halg hα hα' hK₀ hB hA hb hR hcut hD hT he
  have hγ := fraction_pos hC
  have hγ' := fraction_lt hC
  let Y := 2*B*volumeFactor 1
  have hY : 0 ≤ Y := mul_nonneg (by positivity) (factor_nonneg 1)
  refine ⟨majorRadius K₀ C₀ (fraction C),C*(2+Y),c*fraction C/8,smallRate C c,
    majorRadius_gt _ _ _,by positivity,by positivity,smallRate_pos hC hc',?_⟩
  intro F hF K hK n hn m hm δ hδ he' hQ
  let L := logError δ
  let N := order (fraction C) K L
  have hk := hK₀.trans_le hK
  have hm₀ : 0 ≤ L := zero_le_one.trans (logError_ge hδ)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := order_bounds hK₀ hK hγ hγ' hQ hm₀
  have hr' : 2*(c*fraction C/8)*Q K L ≤ c*(N:ℝ) := by
    change fraction C*Q K L/4 ≤ (N:ℝ) at h₂
    linarith only [mul_le_mul_of_nonneg_left h₂ hc'.le]
  have hx := X_mono (hA _ hn) (hA _ hm) (le_refl (1/2:ℝ)) hr'
  have hv := uniform_negative hpair hB (hA _ hn) (hA _ hm) (hb _ hn) (hb _ hm)
  have ha := data_decay hk hC hδ h₆ h₅ h₃ h₄ he'
    (show smallRate C c ≤ 1/4 from min_le_left _ _)
  have hb' := tail_decay hc' (negative_nn n m) hv
    (hk.le.trans (q_lower hk hm₀)) h₂
  apply (hx.trans (hh F hF K hK N h₁ n hn m hm)).trans
  exact (mul_le_mul_of_nonneg_left (add_le_add ha hb') hC.le).trans_eq
    (by simp only [Y,L] <;> ring)

#print axioms corollary_3_1

end Helmholtz.Direct.Comparison
end
