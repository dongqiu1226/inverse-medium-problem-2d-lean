import WFC3Copies
import WFC3Dyadic
import Helmholtz.P1S6ChannelBuild
import Helmholtz.P1S6Background

/-! TeX 2182–2249. A single, explicit P1Flow.Model with the chart,
channel, strict margin on the signed supports and arbitrarily small C¹ norm.
The number P of dyadic widths remains free. -/
noncomputable section
open Set Helmholtz.Data
open Helmholtz.Instability.P1Flow
open scoped ContDiff
namespace Helmholtz.Instability.Strip

def frequency (R : ℕ) := Real.pi / spacing R

theorem frequency_pos (R : ℕ) : 0 < frequency R := div_pos Real.pi_pos (spacing_pos R)

theorem half_length (R : ℕ) : Real.pi / frequency R = spacing R := by
  unfold frequency
  exact div_div_cancel₀ Real.pi_ne_zero

/-- P is chosen after the width, to permit Sobolev averaging. -/
structure LensData (R P : ℕ) where
  w : ℝ
  positive : 0 < w
  upper : w ≤ 1/8
  count : 0 < P
  small : ∀ z, |lens (frequency R) w P z| ≤ 1/100 ∧
    ‖fderiv ℝ (lens (frequency R) w P) z‖ ≤ 1/100

theorem lens_data (R : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ℝ, ∀ P : ℕ, 0 < P → ∃ h : LensData R P, h.w = w ∧
      ∀ z, |lens (frequency R) w P z| ≤ ε ∧ ‖fderiv ℝ (lens (frequency R) w P) z‖ ≤ ε := by
  obtain ⟨w,hw,hu,h⟩ := lens_small (frequency R) (lt_min hε (by norm_num : (0:ℝ)<1/100))
  refine ⟨w,fun P hp => ⟨⟨w,hw,hu,hp,fun z => ?_⟩,rfl,fun z => ?_⟩⟩
  · exact ⟨(h P hp z).1.trans (min_le_right _ _),(h P hp z).2.trans (min_le_right _ _)⟩
  · exact ⟨(h P hp z).1.trans (min_le_left _ _),(h P hp z).2.trans (min_le_left _ _)⟩

def axis (i : Fin 2) : Plane := EuclideanSpace.single i 1

theorem axis_unit (i : Fin 2) : ‖axis i‖ = 1 := by simp [axis]

theorem axis_coord (i : Fin 2) (z : Plane) : inner ℝ (axis i) z = z i := by
  simp [axis,EuclideanSpace.inner_single_left]

namespace LensData
variable {R P : ℕ} (h : LensData R P)

/-- The signed patches use a narrow fraction of the plateau. This leaves room for the 1−4δ edge test simultaneously with n₀ ≥ 1−δ/2. -/
def W := width h.w P / 16

theorem W_pos : 0 < h.W := div_pos (width_bounds h.positive _).1 (by norm_num)

theorem W_le : h.W ≤ width h.w P :=
  div_le_self (width_bounds h.positive P).1.le (by norm_num)

theorem W_upper : h.W ≤ 1/8 := h.W_le.trans ((width_bounds h.positive _).2.trans h.upper)

theorem lens_inside :
    tsupport (lens (frequency R) h.w P) ⊆ Metric.ball 0 (1/2 : ℝ) :=
  lens_support _ h.positive h.upper _

theorem copies_inside :
    tsupport (signedCopies R h.W) ⊆ Metric.ball 0 (1/2 : ℝ) :=
  copies_support R h.W_pos h.W_upper

def model : Model Plane where
  r := lens (frequency R) h.w P
  χ := signedCopies R h.W
  ℓ := EuclideanSpace.proj 1
  norm := projection_le 1
  sr := smooth_lens _ _ _
  cr := (isCompact_closedBall (0:Plane) (1/2)).of_isClosed_subset
    (isClosed_tsupport _) (h.lens_inside.trans Metric.ball_subset_closedBall)
  sc := smooth_copies _ _
  cc := (isCompact_closedBall (0:Plane) (1/2)).of_isClosed_subset
    (isClosed_tsupport _) (h.copies_inside.trans Metric.ball_subset_closedBall)

theorem profile_eq {z : Plane} (hx : z 0 ∈ Ioo (-(1/4)) (1/4)) (hy : |z 1| ≤ h.W) :
    1 + h.model.r z = profile (frequency R) (z 1) :=
  (lens_eq _ _ _ z).trans (strip_identity horizontal_plateau vertical_plateau
    h.positive _ h.count hx (hy.trans h.W_le))

theorem chart : h.model.Chart (axis 0) (axis 1) (-(1/4)) (1/4) h.W (frequency R) := by
  refine ⟨axis_unit _,fun z => ?_,fun z hz => ?_⟩
  · rw [axis_coord,axis_coord,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,
      Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  · rw [Model.InStrip,axis_coord,axis_coord] at hz
    rw [h.profile_eq hz.1 hz.2.le,axis_coord,profile,one_div,inv_pow]

theorem patches {z : Plane} (hz : z ∈ tsupport h.model.χ) :
    z 0 ∈ Ioo (-(1/4)) (1/4) ∧ 0 < |z 1| ∧ |z 1| < h.W/2 := by
  obtain ⟨hx,hy,hu⟩ := copies_region R h.W_pos hz
  rw [abs_le] at hx
  exact ⟨⟨by linarith [hx.1],by linarith [hx.2]⟩,by linarith [h.W_pos],by linarith [h.W_pos]⟩

theorem background_ok : h.model.Background := by
  constructor
  · intro z
    change 1/2 < 1 + lens (frequency R) h.w P z ∧ 1 + lens (frequency R) h.w P z ≤ 1
    constructor
    · linarith [(abs_le.mp (h.small z).1).1]
    · linarith [lens_nonpos (frequency R) h.w P z]
  · intro z
    rw [riesz_inner]
    have hs : ‖fderiv ℝ h.model.r z‖ ≤ 1/100 := (h.small z).2
    have hr : |h.model.r z| ≤ 1/100 := (h.small z).1
    by_cases hz : z ∈ tsupport h.model.r
    · have hu := h.lens_inside hz
      rw [Metric.mem_ball,dist_zero_right] at hu
      have hf := ((fderiv ℝ h.model.r z).le_opNorm z).trans
        (mul_le_of_le_one_right (norm_nonneg _) (by linarith))
      rw [Real.norm_eq_abs] at hf
      linarith [(abs_le.mp hr).1,(abs_le.mp hf).1]
    rw [fderiv_of_notMem_tsupport ℝ hz,ContinuousLinearMap.zero_apply]
    linarith [(abs_le.mp hr).1]
  · intro z hz
    have hu := h.copies_inside hz
    rw [Metric.mem_ball,dist_zero_right] at hu
    refine ⟨hu.le,?_⟩
    obtain ⟨hx,hy,ht⟩ := h.patches hz
    have hp := h.profile_eq hx (by linarith [h.W_pos])
    have hc := Real.one_lt_cosh.mpr (mul_ne_zero (frequency_pos R).ne' (abs_pos.mp hy))
    have hi := inv_lt_one_of_one_lt₀ hc
    have hn := (inv_pos.mpr (Real.cosh_pos (frequency R * z 1)))
    rw [profile] at hp
    nlinarith

theorem channel :
    ∃ c : ℝ, c < 1 ∧ h.model.Channel (axis 0) (axis 1) (-(1/4)) (1/4) (h.W/2) c := by
  let a := Real.cosh (frequency R * (h.W/2))
  have ha : 1 < a := Real.one_lt_cosh.mpr
    (mul_pos (frequency_pos R) (half_pos h.W_pos)).ne'
  have hp := zero_lt_one.trans ha
  have hi := inv_lt_one_of_one_lt₀ ha
  have hn := inv_pos.mpr hp
  refine ⟨(1+a⁻¹)/2,by linarith,h.model.channel_of_chart h.chart (axis_unit _)
    (half_lt_self h.W_pos) (fun z => (h.small z).2) (by linarith) ?_ ?_⟩
  · change 1/a^2 < ((1+a⁻¹)/2)^2
    rw [one_div,← inv_pow]
    nlinarith
  intro z hz
  rw [Model.InStrip,axis_coord,axis_coord]
  exact ⟨(h.patches hz).1,(h.patches hz).2.2⟩

#print axioms W_pos
#print axioms W_le
#print axioms W_upper
#print axioms lens_inside
#print axioms copies_inside
#print axioms model
#print axioms profile_eq
#print axioms chart
#print axioms patches
#print axioms background_ok
#print axioms channel
end LensData
#print axioms frequency_pos
#print axioms half_length
#print axioms lens_data
#print axioms axis_unit
#print axioms axis_coord
end Helmholtz.Instability.Strip
end
