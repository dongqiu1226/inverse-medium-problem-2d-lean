import CoTransportMollifier

/-!
Lemma 5.2, lines 1507–1527. Classification A.
The Cartesian Laplacian is the trace of the real second derivative
in the coordinate basis used for the travel time eikonal equation.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

def laplace (b : ScalarField) (x : Plane) :=
  ∑ i : Fin 2, fderiv ℝ (fderiv ℝ b) x (basisVec i) (basisVec i)

theorem laplace_two (b : ScalarField) (x : Plane) :
    laplace b x =
      fderiv ℝ (fderiv ℝ b) x (basisVec 0) (basisVec 0) +
      fderiv ℝ (fderiv ℝ b) x (basisVec 1) (basisVec 1) := by
  rw [laplace,Fin.sum_univ_two]

theorem laplace_abs {f : ScalarField} {x : Plane} {C : ℝ}
    (h : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C) : |laplace f x| ≤ 2*C := by
  let D := fderiv ℝ (fderiv ℝ f) x
  have hv (i : Fin 2) : ‖basisVec i‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    fin_cases i <;> simp [basisVec]
  have hh (i : Fin 2) : |D (basisVec i) (basisVec i)| ≤ C := by
    rw [← Real.norm_eq_abs]
    have h₁ := D.le_opNorm (basisVec i)
    have h₂ := (D (basisVec i)).le_opNorm (basisVec i)
    rw [hv,mul_one] at h₁ h₂
    exact h₂.trans (h₁.trans h)
  rw [laplace_two,two_mul]
  exact (abs_add_le _ _).trans (add_le_add (hh 0) (hh 1))

#print axioms laplace_two
#print axioms laplace_abs
end Helmholtz.Paper.WKB
end
