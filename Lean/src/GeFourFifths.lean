import GePhaseBand
import OpticalContrast

/-!
Lemma 5.4, lines 1589 and 1617. Classification C.
Use the previously proved periodic fourth-order stencil, valid up to
C^(4,1). The bound is homogeneous also for Y = 0. The physical field
is the real L² difference with the support convention of Section 5.
-/

noncomputable section
namespace Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

open Helmholtz.Simple.OpticalEstimate

theorem regular_first {w : Phase} {M : ℝ} (hc : Regular w M) : firstRegular w := by
  let e : Pair := (0,1)
  have hx (x y : ℝ) : HasDerivAt (fun s ↦ w s y) (D₁ w (x,y) firstAxis) x := by
    have h : HasDerivAt (fun s : ℝ ↦ (s,y)) firstAxis x :=
      (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
    exact (hc.1 (x,y)).hasFDerivAt.comp_hasDerivAt x h
  have hy (x y : ℝ) : HasDerivAt (w x) (D₁ w (x,y) e) y := by
    have h : HasDerivAt (fun s : ℝ ↦ (x,s)) e y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
    exact (hc.1 (x,y)).hasFDerivAt.comp_hasDerivAt y h
  refine ⟨hc.1.continuous,tangent_cont hc,?_,
    fun x y ↦ (hx x y).differentiableAt,fun x y ↦ (hy x y).differentiableAt⟩
  have he : Function.uncurry (second w) = fun z ↦ D₁ w z e :=
    funext fun z ↦ (hy z.1 z.2).deriv
  unfold Joint
  rw [he]
  exact hc.2.1.continuous.clm_apply continuous_const

theorem regular_enlarge {w : Phase} {M : ℝ} (hc : Regular w M) : Regular w (M+1) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hc
  exact ⟨h₁,h₂,h₃,h₄,fun x y ↦ (h₅ x y).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))⟩

theorem tangent_fifths {L M : ℝ} {w : Phase} (hL : 0 < L) (hM : 0 ≤ M)
    (hc : Regular w M) (hp : ∀ t, Function.Periodic (fun s ↦ w s t) L) :
    (energy L (tangent w))^5 ≤ 97^5 * (L^2*(M+1)^2) * (twoNorm L w)^8 := by
  have ht := energy_nonneg hL.le (tangent_cont hc)
  have h : 0 < L^2*(M+1)^2 := by positivity
  have he := optimize_step (ε := energy L w) h (show (0:ℝ)<1 by norm_num) ht
    (fun s hs he ↦ by
      simpa only [mul_assoc] using balanced hL.le (regular_enlarge hc) (by linarith) hp hs
        (by simpa using he))
  rw [one_pow,one_mul] at he
  rw [show (8:ℕ) = 2*4 by decide,pow_mul,two_sq hL.le hc.1.continuous]
  exact he

theorem tenth_scale {X Y C : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hC : 0 ≤ C)
    (h : X^10 ≤ C*Y^8) : X ≤ C^((1:ℝ)/10)*Y^((4:ℝ)/5) := by
  have hu := Real.rpow_le_rpow (by positivity) h (show (0:ℝ) ≤ 1/10 by norm_num)
  rw [Real.mul_rpow hC (by positivity),← Real.rpow_natCast X,
    ← Real.rpow_mul hX,← Real.rpow_natCast Y,← Real.rpow_mul hY] at hu
  norm_num at hu ⊢
  exact hu

def physicalCost (U L M : ℝ) :=
  ((4*U)^5 * (97^5*(L^2*(M+1)^2)))^((1:ℝ)/10)

open Helmholtz.Simple.OpticalComparison in
theorem physical_four_fifths {b U L M : ℝ} {w : Phase}
    {d a : Medium} {v : Physical} (hb : 1 < b) (hu : UpperPair b U d a)
    (hv : IsDifference v d a) (hL : 0 < L) (hM : 0 ≤ M)
    (hc : Regular w M) (hp : ∀ t, Function.Periodic (fun s ↦ w s t) L)
    (hr : 2*π*‖opticalL2 d b - opticalL2 a b‖^2 ≤ energy L (PhaseLift.tangent w)) :
    ‖v‖ ≤ physicalCost U L M * (twoNorm L w)^((4:ℝ)/5) := by
  have hu₀ := upper_pos hb hu
  have h₁ : ‖opticalL2 d b - opticalL2 a b‖^2 ≤ energy L (PhaseLift.tangent w) :=
    (le_mul_of_one_le_left (sq_nonneg _) (by linarith [Real.pi_gt_three])).trans hr
  have h₂ := (energy_optical hv hb hu).trans
    (mul_le_mul_of_nonneg_left h₁ (by positivity))
  apply tenth_scale (norm_nonneg _) (two_nonneg _ _) (by positivity)
  rw [show (10 : ℕ) = 2*5 by decide,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) h₂ 5).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (tangent_fifths hL hM hc hp) (by positivity)

#print axioms regular_first
#print axioms regular_enlarge
#print axioms tangent_fifths
#print axioms tenth_scale
#print axioms physical_four_fifths
end Helmholtz.Simple.PhaseLift.Single
end
