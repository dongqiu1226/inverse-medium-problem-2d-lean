import GeRigidSymmetry

/-!
Lemma 5.3, lines 1557–1571. Classification C.
The radius b is not absorbed in the endpoint variable. On an open
lap the Euclidean chord equals 2b sin((t-s)/(2b)).
-/

noncomputable section
namespace Helmholtz.Simple.Rigidity
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real

variable {b s t u : ℝ}

def arcTangent (b s : ℝ) : Plane :=
  !₂[-Real.sin (s/b),Real.cos (s/b)]

theorem arc_derivative (hb : 0 < b) (s : ℝ) :
    HasDerivAt (boundaryPoint b) (arcTangent b s) s := by
  have he : boundaryPoint b =
      fun x ↦ (b*Real.cos (x/b)) • (!₂[1,0] : Plane) +
        (b*Real.sin (x/b)) • (!₂[0,1] : Plane) := by
    funext x
    ext i
    fin_cases i <;> simp [boundaryPoint]
  have hi := (hasDerivAt_id' s).div_const b
  have h₀ := (hi.cos.const_mul b).smul_const (!₂[1,0] : Plane)
  have h₁ := (hi.sin.const_mul b).smul_const (!₂[0,1] : Plane)
  rw [he]
  refine (h₀.add h₁).congr_deriv ?_
  ext i
  fin_cases i <;> simp [arcTangent] <;> field_simp

theorem chord_square (b s t : ℝ) :
    ‖boundaryPoint b t - boundaryPoint b s‖^2 =
      (2*b*Real.sin ((t-s)/(2*b)))^2 := by
  have he : t/b-s/b = 2*((t-s)/(2*b)) := by
    by_cases hb : b = 0
    · simp [hb]
    field_simp
    <;> ring
  have hh : Real.cos (t/b)*Real.cos (s/b) + Real.sin (t/b)*Real.sin (s/b) =
      1 - 2*Real.sin ((t-s)/(2*b))^2 := by
    rw [← Real.cos_sub,he,Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq ((t-s)/(2*b))]
  rw [Helmholtz.Paper.WKB.coord_norm]
  simp [boundaryPoint]
  linear_combination b^2 * Real.sin_sq_add_cos_sq (s/b) +
    b^2 * Real.sin_sq_add_cos_sq (t/b) - 2*b^2*hh

theorem sine_positive (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) (circulation b)) :
    0 < Real.sin (u/(2*b)) := by
  apply Real.sin_pos_of_pos_of_lt_pi (div_pos hu.1 (by positivity))
  rw [div_lt_iff₀ (by positivity)]
  unfold circulation at hu
  linarith [hu.2]

theorem arc_length (hb : 0 < b) (h : t-s ∈ Ioo (0:ℝ) (circulation b)) :
    ‖boundaryPoint b t - boundaryPoint b s‖ = 2*b*Real.sin ((t-s)/(2*b)) := by
  have hp := sine_positive hb h
  have hv : 0 < 2*b*Real.sin ((t-s)/(2*b)) := by positivity
  nlinarith [chord_square b s t,norm_nonneg (boundaryPoint b t - boundaryPoint b s)]

theorem arc_distinct (hb : 0 < b) (hu : u ∈ Ioo (0:ℝ) (circulation b)) (s : ℝ) :
    boundaryPoint b s ≠ boundaryPoint b (s+u) := by
  have hu' : s+u-s ∈ Ioo (0:ℝ) (circulation b) := by simpa using hu
  have he := arc_length (s := s) hb hu'
  have hp := sine_positive hb hu'
  intro ha
  rw [← ha,sub_self,norm_zero] at he
  exact (mul_pos (by positivity) hp).ne he

#print axioms arc_derivative
#print axioms chord_square
#print axioms sine_positive
#print axioms arc_length
#print axioms arc_distinct
end Helmholtz.Simple.Rigidity
end
