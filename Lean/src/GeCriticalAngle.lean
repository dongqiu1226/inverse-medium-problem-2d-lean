import GeCriticalEntry

/-!
Lemma 5.6, lines 1739–1742. Classification C.
The sign of the normal component is fixed by entrance. Equality
of the tangential momenta therefore recovers the two unit vectors.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary.Critical
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.Rigidity Helmholtz.Paper.WKB
open scoped Topology ContDiff Real

variable {b R s : ℝ} {v w : Plane}

theorem Reaches.rigid (h : Reaches b R s v) (g : Reaches b R s w)
    (hr : 1 < R) (hb : R < b)
    (he : inner ℝ v (arcTangent b s) = inner ℝ w (arcTangent b s)) : v = w := by
  have hv := (angleFloor_pos hr hb).trans_le (h.bound hr hb).1
  have hw := (angleFloor_pos hr hb).trans_le (g.bound hr hb).1
  have h₀ := frame_squares v (arcTangent b s)
  have h₁ := frame_squares w (arcTangent b s)
  rw [h.1,he] at h₀
  rw [g.1] at h₁
  have hh : normalPart b s v = normalPart b s w := by
    unfold normalPart inward at hv hw ⊢
    nlinarith
  have h₂ := frame_squares (v-w) (arcTangent b s)
  unfold normalPart inward at hh
  rw [inner_sub_left,inner_sub_left,he,hh,tangent_unit] at h₂
  have hz : ‖v-w‖^2 = 0 := by simpa using h₂.symm
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (v-w)]))

theorem tangent_derivative (hb : 0 < b) (s : ℝ) :
    HasDerivAt (arcTangent b) (b⁻¹ • inward b s) s := by
  have he (t : ℝ) : arcTangent b t = b⁻¹ • quarter (boundaryPoint b t) := by
    rw [radial_position,map_smul,inward,quarter_twice,smul_neg,← neg_smul,
      neg_neg,inv_smul_smul₀ hb.ne']
  have hd := quarter.hasFDerivAt.comp_hasDerivAt s (arc_derivative hb s)
  have hf := hd.const_smul b⁻¹
  rw [show arcTangent b = _ from funext he]
  exact hf

theorem transverse (v : Plane) (b s : ℝ) :
    inner ℝ (arcTangent b s) (quarter v) = -normalPart b s v := by
  change inner ℝ (arcTangent b s) (quarterLinear v) =
    -inner ℝ v (quarterLinear (arcTangent b s))
  simp [PiLp.inner_apply,quarterLinear,Fin.sum_univ_two,Real.inner_apply]
  <;> ring

#print axioms Reaches.rigid
#print axioms tangent_derivative
#print axioms transverse
end Helmholtz.Paper.Stationary.Critical
end
