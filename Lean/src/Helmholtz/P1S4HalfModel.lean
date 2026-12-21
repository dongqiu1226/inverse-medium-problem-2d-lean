import Helmholtz.P1S4HalfRead
import Helmholtz.P1S4MomentumDiff

/-! Lemmas 4.2 and 4.4, C. Transfer the free half-order
modulus to the physical resolvent using its exact factorization.
No reciprocal differentiability of the spectral multiplier is needed. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces
open scoped Real InnerProduct
namespace Helmholtz.P1S4Resolvent

variable {m : Plane → ℝ} {h c C E : ℝ}

def regularCost (c C E : ℝ) :=
  (C/c*Real.sqrt C) * (Real.sqrt C*halfCost C + E/Real.sqrt c*area C)

theorem regular_nonneg (hc : 0 < c) (hC : 0 < C) (he : 0 ≤ E) : 0 ≤ regularCost c C E := by
  unfold regularCost area halfCost
  positivity

theorem Model.read_modulus (L : Model m h c C) (hh : 0 < h) (hone : h ≤ 1)
    (he : 0 ≤ E) (hm : ∀ x y, |m x-m y| ≤ E*‖x-y‖) :
    ∃ u, Read L.J u (constant c C / h) ∧ Modulus u h (regularCost c C E) := by
  have hc := L.lower
  have hC := L.upper
  have ha : 0 ≤ area C / h := by unfold area; positivity
  obtain ⟨u,hu,hm'⟩ := L.action.read_modulus hC hh
  have hb (x) : |Real.sqrt (m x)| ≤ Real.sqrt C := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (L.bounds _).2
  have h₁ := hu.compose L.M L.S L.smooth.sqrt hb L.mass
  rw [L.identity]
  refine ⟨_,h₁.enlarge ?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right L.norm_S ha)
      (Real.sqrt_nonneg C)).trans_eq ?_
    rw [constant,← mul_assoc,← mul_assoc,mul_right_comm (Real.sqrt C),← sq,Real.sq_sqrt hC.le]
    ring
  intro r hr hR x y hx
  have hd : ‖x-y‖ ≤ r := by
    rw [← dist_eq_norm]
    exact hx.trans ((mul_le_of_le_one_left (sq_nonneg _) hone).trans (sq_le hr hR))
  have hx' : |Real.sqrt (m x)-Real.sqrt (m y)| ≤ (E/Real.sqrt c)*r :=
    (sqrt_diff hc (L.bounds x).1 (L.bounds y).1).trans
      ((div_le_div_of_nonneg_right ((hm x y).trans (mul_le_mul_of_nonneg_left hd he))
        (Real.sqrt_nonneg c)).trans_eq (by ring))
  let v := fun z => (Real.sqrt (m z):ℂ) • u z
  have hv : ‖v x-v y‖ ≤ (Real.sqrt C*halfCost C+E/Real.sqrt c*area C)*r/h := by
    have ht : v x-v y = (Real.sqrt (m x):ℂ) • (u x-u y) +
        ((Real.sqrt (m x):ℂ)-(Real.sqrt (m y):ℂ)) • u y := by
      unfold v
      rw [smul_sub,sub_smul]
      abel
    rw [ht]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs]
    refine (add_le_add (mul_le_mul (hb x) (hm' r hr hR x y hx) (norm_nonneg _) (by positivity))
      (mul_le_mul hx' (hu.bound y) (norm_nonneg _) (by positivity))).trans_eq ?_
    ring
  change ‖(Real.sqrt (m x):ℂ) • (L.S†) (u x)-(Real.sqrt (m y):ℂ) • (L.S†) (u y)‖ ≤ _
  rw [← map_smul,← map_smul,← map_sub]
  refine ((L.S†).le_opNorm (v x-v y)).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact (mul_le_mul L.norm_S hv (norm_nonneg _) (by positivity)).trans_eq
    (by unfold regularCost; ring)

#print axioms regular_nonneg
#print axioms Model.read_modulus
end Helmholtz.P1S4Resolvent
end
