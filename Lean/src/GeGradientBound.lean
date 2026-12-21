import GeGradientScale

/-!
Section 5, equations interpol and quadraticphase, lines 1548–1555
and 1607–1615. Classification C. This is the j=1 estimate used in
the phase split. The constants are uniform over the entire Hölder
class on the same torus.
-/

noncomputable section
namespace Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

def gradientConstant (n : ℕ) (β L H W : ℝ) :=
  (spatialDivider n L W)^2 *
    Real.sqrt (24*sampleCost n + 24*(maskCost (order n β) n * H)^2)

theorem gradientConstant_pos (n : ℕ) (β H : ℝ) {L W : ℝ}
    (hL : 0 < L) (hW : 0 ≤ W) : 0 < gradientConstant n β L H W := by
  have hd := zero_lt_one.trans_le (divider_lower n hL hW)
  have hp := sampleCost_pos n
  unfold gradientConstant
  positivity

theorem from_grad_energy {Y m R a b C : ℝ} (hy : 0 < Y) (hm : 5 ≤ m)
    (hR : 0 < R) (hC : 0 ≤ C)
    (h : (spatialRadius m Y / R)^4*(a^2+b^2) ≤ C*Y^2) :
    |a| ≤ R^2*Real.sqrt C*Y^(gradExponent m) ∧
    |b| ≤ R^2*Real.sqrt C*Y^(gradExponent m) := by
  let q := spatialRadius m Y
  have hq : 0 < q := radius_pos m hy
  have hh : q^4 * (a^2+b^2) ≤ R^4*(C*Y^2) := by
    have h₁ := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ R^4)
    refine (show q^4*(a^2+b^2) = R^4*((q/R)^4*(a^2+b^2)) by field_simp).trans_le h₁
  have he : q^4 * (a^2+b^2) ≤ q^4 * (R^2*Real.sqrt C*Y^(gradExponent m))^2 := by
    refine hh.trans_eq ?_
    calc
      _ = R^4*(C*(q^2 * Y^(gradExponent m))^2) := by rw [radius_gradient hm hy]
      _ = _ := by rw [mul_pow (R^2*_),mul_pow (R^2),Real.sq_sqrt hC]; ring
  have h₁ := le_of_mul_le_mul_left he (by positivity : 0 < q^4)
  have h₂ : 0 ≤ R^2*Real.sqrt C*Y^(gradExponent m) := by positivity
  constructor
  · nlinarith [sq_abs a,sq_nonneg b]
  · nlinarith [sq_abs b,sq_nonneg a]

theorem gradient_interpolation {w : Phase} {n : ℕ} {L H W M β : ℝ}
    (hL : 0 < L) (hβ : 0 < β) (hH : 0 ≤ H) (hW : 0 ≤ W)
    (hm : 5 ≤ order n β) (hc : Regular w M)
    (hw : HolderTop w (n+1) β H) (hp : periodic2 w L)
    (hb : ∀ x y, |w x y| ≤ W) (hy : 0 < twoNorm L w) :
    gradientLe w (envelopeG (gradientConstant n β L H W) (order n β) L w) := by
  let m := order n β
  let Y := twoNorm L w
  let R := spatialDivider n L W
  let r := spatialRadius m Y / R
  let c := maskCost m n * H
  have ht := amplitude_bound hL.le hW (regular_first hc).1 hb
  obtain ⟨hr,hs,hk⟩ := local_radius hm hy hL hW ht n
  have hR := zero_lt_one.trans_le (divider_lower n hL hW)
  have h₀ := sampleCost_pos n
  intro x y
  have he := grad_energy hc hw hH hβ hL.le hp hr.le hs x y
  apply from_grad_energy hy hm hR (by positivity :
    0 ≤ 24 * sampleCost n + 24*c^2)
  have h₂ : (r*r^m)^2 ≤ Y^2 :=
    pow_le_pow_left₀ (mul_nonneg hr.le (Real.rpow_nonneg hr.le _)) hk 2
  rw [add_mul]
  exact he.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left h₂ (show (0:ℝ) ≤ 24*c^2 by positivity)))

#print axioms gradientConstant_pos
#print axioms from_grad_energy
#print axioms gradient_interpolation
end Helmholtz.Simple.PhaseLift.Single
end
