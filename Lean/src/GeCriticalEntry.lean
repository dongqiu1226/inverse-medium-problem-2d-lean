import GeStationaryPhysical
import GeRigidBoundaryPair
import GeArcHessian

/-!
Lemma 5.6, lines 1739–1742. Classification C.
Use the straight exterior piece from the measuring circle to the
larger interior disk. Its endpoint is enough to bound the angle.
All derivatives on the circle are in arclength.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary.Critical
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.Rigidity Helmholtz.Paper.WKB
open scoped Topology ContDiff Real

def inward (b s : ℝ) := quarter (arcTangent b s)
def normalPart (b s : ℝ) (v : Plane) := inner ℝ v (inward b s)
def angleFloor (b R : ℝ) := (b-R)/(2*b)

def Reaches (b R s : ℝ) (v : Plane) :=
  ‖v‖ = 1 ∧ ∃ r : ℝ, 0 < r ∧ ‖boundaryPoint b s + r • v‖ ≤ R

variable {b R s : ℝ} {v w : Plane}

theorem tangent_unit (b s : ℝ) : ‖arcTangent b s‖ = 1 := by
  have he : ‖arcTangent b s‖^2 = 1 := by
    rw [coord_norm]
    simpa [arcTangent] using Real.sin_sq_add_cos_sq (s/b)
  nlinarith [norm_nonneg (arcTangent b s)]

theorem inward_unit (b s : ℝ) : ‖inward b s‖ = 1 := by
  rw [inward,quarter_norm,tangent_unit]

theorem radial_position (b s : ℝ) : boundaryPoint b s = (-b) • inward b s := by
  change boundaryPoint b s = (-b) • quarterLinear (arcTangent b s)
  ext i
  fin_cases i <;> simp [boundaryPoint,quarterLinear,arcTangent] <;> ring

theorem angleFloor_pos (hr : 1 < R) (hb : R < b) : 0 < angleFloor b R :=
  div_pos (sub_pos.mpr hb) (mul_pos zero_lt_two (zero_lt_one.trans (hr.trans hb)))

theorem Reaches.bound (h : Reaches b R s v) (hr : 1 < R) (hb : R < b) :
    normalPart b s v ∈ Icc (angleFloor b R) 1 := by
  obtain ⟨hn,r,hp,hy⟩ := h
  have h₀ := zero_lt_one.trans (hr.trans hb)
  have h₁ := norm_sub_le (boundaryPoint b s + r • v) (boundaryPoint b s)
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hp,hn,mul_one,
    boundary_radius h₀] at h₁
  have h₂ := real_inner_le_norm (boundaryPoint b s + r • v) (-inward b s)
  rw [norm_neg,inward_unit,mul_one] at h₂
  have h₃ := h₂.trans hy
  rw [inner_neg_right,inner_add_left,radial_position,real_inner_smul_left,
    real_inner_smul_left,real_inner_self_eq_norm_sq,inward_unit] at h₃
  have hw : 0 < inner ℝ v (inward b s) := by
    by_contra! hh
    linarith [mul_nonpos_of_nonneg_of_nonpos hp.le hh]
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < 2*b)).mpr
    unfold normalPart
    nlinarith [mul_le_mul_of_nonneg_right (show r ≤ 2*b by linarith) hw.le]
  · simpa only [normalPart,hn,inward_unit,mul_one] using! real_inner_le_norm v (inward b s)

#print axioms tangent_unit
#print axioms inward_unit
#print axioms radial_position
#print axioms angleFloor_pos
#print axioms Reaches.bound
end Helmholtz.Paper.Stationary.Critical
end
