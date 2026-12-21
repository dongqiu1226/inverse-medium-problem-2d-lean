import OpticalBand

/-!
Section 5. Transfer the optical energy to the actual L² difference of
the two coefficients. The support radius is one, the measurement radius
is b > 1. Neither pointwise evaluation of an L² class nor an arbitrary
choice of representative is used in the hypotheses.
-/
noncomputable section
namespace Helmholtz.Simple.OpticalEstimate
open Helmholtz.Data MeasureTheory Set Metric Filter
open Helmholtz.Simple.OpticalComparison Helmholtz.Simple.CircularData
open Helmholtz.Simple.ContinuousBand
open scoped Topology ContDiff Real


abbrev Physical := Lp ℝ 2 (volume : Measure Plane)

def IsDifference (v : Physical) (d a : Medium) : Prop :=
  (v : Plane → ℝ) =ᵐ[volume] (fun x => d.n x - a.n x) ∧
    ∀ᵐ x ∂(volume : Measure Plane), 1 ≤ ‖x‖ → v x = 0

def UpperPair (b U : ℝ) (d a : Medium) : Prop :=
  ∀ x ∈ closedBall (0:Plane) b, d.n x ≤ U ∧ a.n x ≤ U

theorem upper_pos {b U : ℝ} (hb : 1 < b) {d a : Medium}
    (hu : UpperPair b U d a) : 0 < U :=
  (d.pos 0).trans_le (hu 0 (mem_closedBall_self (by linarith))).1

theorem energy_eq {v : Physical} {d a : Medium} (hv : IsDifference v d a)
    {b : ℝ} (hb : 1 < b) : ‖v‖^2 = ∫ x, ‖v x‖^2 ∂area b := by
  have hi : ‖v‖^2 = ∫ x, ‖v x‖^2 := by
    simpa only [real_inner_self_eq_norm_sq] using L2.inner_def (𝕜 := ℝ) v v
  rw [hi]
  unfold area
  rw [← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [hv.2] with x hx
  by_cases h : x ∈ ball (0:Plane) b
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h]
    simp only [mem_ball,dist_zero_right,not_lt] at h
    simp [hx (hb.le.trans h)]

theorem energy_optical {v : Physical} {d a : Medium} (hv : IsDifference v d a)
    {b U : ℝ} (hb : 1 < b) (hu : UpperPair b U d a) :
    ‖v‖^2 ≤ 4*U * ‖opticalL2 d b - opticalL2 a b‖^2 := by
  let W := opticalL2 d b - opticalL2 a b
  have hw : ‖W‖^2 = ∫ x, ‖W x‖^2 ∂area b := by
    simpa only [real_inner_self_eq_norm_sq] using L2.inner_def (𝕜 := ℝ) W W
  have hi : Integrable (fun x => ‖v x‖^2) (area b) :=
    (Lp.memLp v).norm.integrable_sq.restrict
  rw [energy_eq hv hb,hw,← integral_const_mul]
  refine integral_mono_ae hi ((Lp.memLp W).norm.integrable_sq.const_mul _) ?_
  filter_upwards [ae_restrict_of_ae hv.1,ae_restrict_mem measurableSet_ball,
    Lp.coeFn_sub (opticalL2 d b) (opticalL2 a b),
    (speed_mem d b).coeFn_toLp,(speed_mem a b).coeFn_toLp] with x hx hin hsub hd ha
  obtain ⟨hd₀,ha₀⟩ := hu x (ball_subset_closedBall hin)
  have ha' : speed a x ^ 2 = a.n x := Real.sq_sqrt (a.pos x).le
  have hd' : speed d x ^ 2 = d.n x := Real.sq_sqrt (d.pos x).le
  have hbd : (speed d x + speed a x)^2 ≤ 4*U := by
    nlinarith only [ha',hd',hd₀,ha₀,sq_nonneg (speed d x - speed a x)]
  have he : v x = (speed d x + speed a x) * (speed d x - speed a x) := by
    change v x = d.n x - a.n x at hx
    nlinarith only [hx,hd',ha']
  change ‖v x‖^2 ≤ 4*U * ‖W x‖^2
  unfold W
  rw [hsub,Pi.sub_apply,opticalL2,opticalL2,hd,ha,Real.norm_eq_abs,sq_abs,
    Real.norm_eq_abs,sq_abs,he,mul_pow]
  exact mul_le_mul_of_nonneg_right hbd (sq_nonneg _)

def prior (b U : ℝ) := 2*π * ((area b).real univ * U^2)

theorem energy_prior {v : Physical} {d a : Medium} (hv : IsDifference v d a)
    {b U : ℝ} (hb : 1 < b) (hu : UpperPair b U d a) :
    2*π * ‖v‖^2 ≤ prior b U := by
  have hD : volume (ball (0:Plane) b) < ⊤ :=
    (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall (0:Plane) b).measure_lt_top
  have hc : Integrable (fun _ : Plane => U^2) (area b) := integrableOn_const hD.ne
  have hi : Integrable (fun x => ‖v x‖^2) (area b) :=
    (Lp.memLp v).norm.integrable_sq.restrict
  unfold prior
  refine mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ 2*π)
  have hconst : (∫ _ : Plane, U^2 ∂area b) = (area b).real univ * U^2 := by
    rw [integral_const,smul_eq_mul]
  rw [energy_eq hv hb,← hconst]
  refine integral_mono_ae hi hc ?_
  filter_upwards [ae_restrict_of_ae hv.1,ae_restrict_mem measurableSet_ball] with x hx hin
  obtain ⟨hd,ha⟩ := hu x (ball_subset_closedBall hin)
  change v x = d.n x - a.n x at hx
  rw [Real.norm_eq_abs,hx]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (abs_le.mpr ⟨by linarith [d.pos x],by linarith [a.pos x]⟩) 2

theorem lift_optical {v : Physical} {d a : Medium} (hv : IsDifference v d a)
    {b U : ℝ} (hb : 1 < b) (hu : UpperPair b U d a)
    {p E : ℝ} (hp : 0 ≤ p) (he : p*(2*π*‖opticalL2 d b - opticalL2 a b‖^2)^5 ≤ E) :
    p*(2*π*‖v‖^2)^5 ≤ (4*U)^5 * E := by
  have hU := upper_pos hb hu
  have h₁ : 2*π*‖v‖^2 ≤ 4*U * (2*π * ‖opticalL2 d b - opticalL2 a b‖^2) := by
    rw [mul_left_comm (4*U)]
    exact mul_le_mul_of_nonneg_left (energy_optical hv hb hu) (by positivity)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 5) hp).trans ?_
  rw [mul_pow,mul_left_comm p]
  exact mul_le_mul_of_nonneg_left he (by positivity)

#print axioms upper_pos
#print axioms energy_eq
#print axioms energy_optical
#print axioms energy_prior
#print axioms lift_optical
end Helmholtz.Simple.OpticalEstimate
end
