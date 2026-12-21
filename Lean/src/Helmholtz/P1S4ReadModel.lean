import Helmholtz.P1S4Model
import Helmholtz.P1S4ReadRow

/-! Lemma 4.2, C. A row of the medium resolvent is obtained
from a row of the free resolvent by adjoint action on the right
and pointwise multiplication by the square root of m on the left. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap FourierTransform
open Helmholtz.Data Helmholtz.Interfaces
open scoped Real ComplexConjugate InnerProduct
namespace Helmholtz.P1S4Resolvent

variable {m : Plane → ℝ} {h c C : ℝ} {K : Op} {u : Plane → State} {D : ℝ}

theorem Read.compose (hu : Read K u D) (M S : Op) (hm : Continuous m)
    (ha : ∀ x, |m x| ≤ C) (hm' : Multiplier m M) :
    Read (M * K * S) (fun x => (m x:ℂ) • ((S†) (u x))) (C*(‖S‖*D)) := by
  refine ⟨(Complex.continuous_ofReal.comp hm).smul ((S†).continuous.comp hu.continuous),?_,?_⟩
  · intro x
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_mul (ha x) _ (norm_nonneg _) ((abs_nonneg _).trans (ha x))
    refine ((S†).le_opNorm (u x)).trans ?_
    rw [adjoint.norm_map]
    exact mul_le_mul_of_nonneg_left (hu.bound _) (norm_nonneg _)
  intro f
  filter_upwards [hm' (K (S f)),hu.acts (S f)] with x h₁ h₂
  change M (K (S f)) x = _
  rw [h₁,h₂,inner_smul_left,Complex.conj_ofReal,adjoint_inner_left]

theorem Read.enlarge (hu : Read K u D) (h : D ≤ C) : Read K u C :=
  ⟨hu.continuous,fun x => (hu.bound x).trans h,hu.acts⟩

def constant (c C : ℝ) := C^2 / c * area C

theorem constant_nonneg (hc : 0 < c) (C : ℝ) : 0 ≤ constant c C := by
  unfold constant area
  positivity

namespace Model
variable (L : Model m h c C)

theorem norm_S : ‖L.S‖ ≤ C/c*Real.sqrt C := by
  have hc := L.lower
  have hC := L.upper
  have h₁ : ‖1 + L.V * L.R‖ ≤ C/c := by
    refine (norm_add_le _ _).trans ?_
    have hone : ‖(1:Op)‖ ≤ 1 := opNorm_le_bound _ zero_le_one (fun f => by simp)
    refine (add_le_add hone ((norm_mul_le _ _).trans
      (mul_le_mul L.hV L.norm_R (norm_nonneg _) ((norm_nonneg _).trans L.hV)))).trans_eq ?_
    field_simp
    ring
  exact (norm_mul_le _ _).trans (mul_le_mul h₁ L.hM (norm_nonneg _) (by positivity))

theorem read (hh : 0 < h) : ∃ u, Read L.J u (constant c C / h) := by
  have hc := L.lower
  have hC := L.upper
  have ha : 0 ≤ area C / h := by unfold area; positivity
  obtain ⟨u,hu⟩ := L.action.read L.upper hh
  have hm (x) : |Real.sqrt (m x)| ≤ Real.sqrt C := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (L.bounds _).2
  have h₁ := hu.compose L.M L.S L.smooth.sqrt hm L.mass
  rw [L.identity]
  refine ⟨_,h₁.enlarge ?_⟩
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right L.norm_S ha)
    (Real.sqrt_nonneg C)).trans_eq ?_
  rw [constant,← mul_assoc,← mul_assoc,mul_right_comm (Real.sqrt C),← sq,Real.sq_sqrt hC.le]
  ring

#print axioms norm_S
#print axioms read
end Model
#print axioms Read.compose
#print axioms Read.enlarge
#print axioms constant_nonneg
end Helmholtz.P1S4Resolvent
end
