import GeWKBTransport
import TravelJet

/-!
Lemma 5.2, lines 1512–1514. Classification C.
The rotated transverse vector is the positive quarter turn of the
radial vector. The trace formula is for the actual Cartesian Hessian.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

open Helmholtz.Concentration.BTwo

def quarterLinear : Plane →ₗ[ℝ] Plane where
  toFun x := !₂[-x 1,x 0]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp

theorem coord_norm (x : Plane) : ‖x‖^2 = x 0^2+x 1^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply,pow_two]

theorem quarter_isometry (x : Plane) : ‖quarterLinear x‖ = ‖x‖ := by
  have he : ‖quarterLinear x‖^2 = ‖x‖^2 := by
    rw [coord_norm,coord_norm]
    simp [quarterLinear]
    <;> ring
  nlinarith [norm_nonneg (quarterLinear x),norm_nonneg x]

def quarter : Plane →L[ℝ] Plane :=
  quarterLinear.mkContinuous 1 (fun x ↦ by rw [one_mul,quarter_isometry])

theorem quarter_twice (x : Plane) : quarter (quarter x) = -x := by
  change quarterLinear (quarterLinear x) = -x
  ext i
  fin_cases i <;> simp [quarterLinear]

theorem quarter_formula (x : Plane) :
    quarter x = (-x 1) • basisVec 0 + x 0 • basisVec 1 := by
  change quarterLinear x = _
  ext i
  fin_cases i <;> simp [quarterLinear,basisVec]

theorem frame_trace (f : ScalarField) (x u : Plane) :
    fderiv ℝ (fderiv ℝ f) x u u +
      fderiv ℝ (fderiv ℝ f) x (quarter u) (quarter u) =
        ‖u‖^2 * laplace f x := by
  let H := fderiv ℝ (fderiv ℝ f) x
  have he : H u u =
      H (u 0 • basisVec 0 + u 1 • basisVec 1)
        (u 0 • basisVec 0 + u 1 • basisVec 1) := by rw [basis_expand]
  change H u u + H (quarter u) (quarter u) = _
  rw [he,quarter_formula,coord_norm,laplace_two]
  unfold H
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

#print axioms coord_norm
#print axioms quarter_isometry
#print axioms quarter_twice
#print axioms quarter_formula
#print axioms frame_trace
end Helmholtz.Paper.WKB
end
