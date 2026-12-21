import AngularDisk

/-!
# The two-dimensional diagonal singularity

Class C, auxiliary estimate for Lemma 5.8. Truncating the inverse
distance gives a bounded integrand. The inner half-ball scales by 1/4
in planar volume and at most 2 in amplitude, so the resulting integral
absorbs with coefficient 1/2. No polar-coordinate formula is assumed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical
namespace Helmholtz.Optimality.AngularParity.Disk
open Helmholtz.Concentration

def ballOne := Metric.ball (0:Plane) 1
def truncated (n : ℕ) (z : Plane) : ℝ :=
  if z ∈ ballOne then min (n:ℝ) ‖z‖⁻¹ else 0
def singular (z : Plane) : ℝ := if z ∈ ballOne then ‖z‖⁻¹ else 0

theorem ball_meas : MeasurableSet ballOne := measurableSet_ball

theorem ball_bound : volume ballOne < ⊤ :=
  (measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top

theorem trunc_meas (n : ℕ) : Measurable (truncated n) := by
  exact Measurable.ite ball_meas (measurable_const.min continuous_norm.measurable.inv)
    measurable_const

theorem singular_meas : Measurable singular :=
  Measurable.ite ball_meas continuous_norm.measurable.inv measurable_const

theorem trunc_pos (n : ℕ) (z : Plane) : 0 ≤ truncated n z := by
  unfold truncated
  split <;> positivity

theorem singular_pos (z : Plane) : 0 ≤ singular z := by
  unfold singular
  split <;> positivity

theorem inside {z : Plane} : z ∈ ballOne ↔ ‖z‖ < 1 := by
  simp [ballOne,Metric.mem_ball,dist_zero_right]

theorem trunc_scaled (n : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    Integrable (fun z : Plane => truncated n (a • z)) := by
  have hc : Measurable (fun z : Plane => truncated n (a • z)) :=
    (trunc_meas n).comp (by fun_prop)
  have hi : Integrable (ballOne.indicator (fun _ : Plane => (n:ℝ))) :=
    (integrable_indicator_iff ball_meas).mpr (integrableOn_const ball_bound.ne)
  refine hi.mono' hc.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg (trunc_pos _ _)]
  by_cases hz : z ∈ ballOne
  · rw [indicator_of_mem hz,truncated]
    split
    · exact min_le_left _ _
    · positivity
  · have h₁ : 1 ≤ ‖z‖ := le_of_not_gt (mt inside.mpr hz)
    have hs : a • z ∉ ballOne := by
      rw [inside,norm_smul,Real.norm_of_nonneg (zero_le_one.trans ha)]
      exact not_lt_of_ge (one_le_mul_of_one_le_of_one_le ha h₁)
    rw [indicator_of_notMem hz,truncated,if_neg hs]

theorem trunc_integrable (n : ℕ) : Integrable (truncated n) := by
  simpa only [one_smul] using trunc_scaled n (le_rfl : (1:ℝ) ≤ 1)

theorem trunc_step (n : ℕ) (z : Plane) :
    truncated n z ≤ ballOne.indicator (fun _ => (2:ℝ)) z + 2*truncated n ((2:ℝ) • z) := by
  have h₀ := trunc_pos n ((2:ℝ) • z)
  by_cases hz : z ∈ ballOne
  · rw [indicator_of_mem hz,truncated,if_pos hz]
    by_cases hi : (2:ℝ) • z ∈ ballOne
    · rw [truncated,if_pos hi,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
        mul_inv_rev]
      have hb := min_le_left (n:ℝ) ‖z‖⁻¹
      have hc := min_le_right (n:ℝ) ‖z‖⁻¹
      rcases le_total (n:ℝ) (‖z‖⁻¹*(2:ℝ)⁻¹) with h|h
      · rw [min_eq_left h]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      · rw [min_eq_right h]
        linarith
    · rw [inside,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hi
      have hs : 0 < ‖z‖ := by linarith
      have hh : ‖z‖⁻¹ ≤ 2 := by rw [← one_div,div_le_iff₀ hs]; nlinarith
      linarith [min_le_right (n:ℝ) ‖z‖⁻¹]
  · rw [indicator_of_notMem hz,truncated,if_neg hz]
    linarith

theorem trunc_total (n : ℕ) :
    (∫ z, truncated n z) ≤ 4*(volume ballOne).toReal := by
  have hb : Integrable (ballOne.indicator (fun _ => (2:ℝ))) volume :=
    (integrable_indicator_iff ball_meas).mpr (integrableOn_const ball_bound.ne)
  have hs := trunc_scaled n (by norm_num : (1:ℝ) ≤ 2)
  have h := integral_mono (trunc_integrable n) (hb.add (hs.const_mul 2)) (trunc_step n)
  change (∫ z, truncated n z) ≤
    ∫ z, ballOne.indicator (fun _ => (2:ℝ)) z + 2 * truncated n ((2:ℝ) • z) at h
  rw [integral_add hb (hs.const_mul 2),integral_indicator ball_meas, setIntegral_const,
    integral_const_mul,Measure.integral_comp_smul volume (truncated n) (2:ℝ),
    finrank_euclideanSpace_fin] at h
  change (∫ z, truncated n z) ≤ (volume ballOne).toReal * 2 +
    2 * (|((2:ℝ)^2)⁻¹| * (∫ z, truncated n z)) at h
  norm_num at h
  linarith

theorem singular_integrable : Integrable singular := by
  let f (n : ℕ) (z : Plane) := ENNReal.ofReal (truncated n z)
  have hmono : Monotone f := by
    intro i j hij z
    apply ENNReal.ofReal_le_ofReal
    unfold truncated
    split
    · exact min_le_min (Nat.cast_le.mpr hij) le_rfl
    · exact le_rfl
  have he : (fun z => ‖singular z‖ₑ) = fun z => ⨆ n, f n z := by
    funext z
    rw [← ofReal_norm_eq_enorm,Real.norm_eq_abs,abs_of_nonneg (singular_pos _)]
    apply le_antisymm
    · refine le_iSup_of_le ⌈‖z‖⁻¹⌉₊ ?_
      unfold f singular truncated
      rw [min_eq_right (Nat.le_ceil _)]
    · apply iSup_le
      intro n
      apply ENNReal.ofReal_le_ofReal
      unfold truncated singular
      split
      · exact min_le_right _ _
      · exact le_rfl
  refine ⟨singular_meas.aestronglyMeasurable,?_⟩
  change (∫⁻ z, ‖singular z‖ₑ) < ⊤
  rw [he,lintegral_iSup (fun n => (trunc_meas n).ennreal_ofReal) hmono]
  refine lt_of_le_of_lt (iSup_le (fun n => ?_))
    (ENNReal.ofReal_lt_top (r := 4*(volume ballOne).toReal))
  have hi := ofReal_integral_eq_lintegral_ofReal (trunc_integrable n)
    (Eventually.of_forall (trunc_pos n))
  exact hi.symm.trans_le (ENNReal.ofReal_le_ofReal (trunc_total n))

def mass := ∫ z : Plane, singular z

theorem mass_nonneg : 0 ≤ mass := integral_nonneg singular_pos

theorem shifted (x : Plane) :
    Integrable (fun y => singular (y-x)) volume ∧ (∫ y, singular (y-x)) = mass := by
  have h : MeasurePreserving (fun y : Plane => y+(-x)) volume volume :=
    measurePreserving_add_right volume (-x)
  have hi : Integrable singular (Measure.map (fun y => y+(-x)) volume) := by
    rw [h.map_eq]
    exact singular_integrable
  simp only [sub_eq_add_neg]
  refine ⟨hi.comp_measurable h.measurable,?_⟩
  rw [← integral_map h.measurable.aemeasurable hi.aestronglyMeasurable,h.map_eq] <;> rfl

theorem disk_distance {x y : Plane} (hx : x ∈ domain) (hy : y ∈ domain) :
    singular (y-x) = ‖x-y‖⁻¹ := by
  have h : y-x ∈ ballOne := inside.mpr (by
    linarith [mem_domain.mp hx,mem_domain.mp hy,norm_sub_le y x])
  rw [singular,if_pos h,norm_sub_rev]

theorem inverse_distance {x : Plane} (hx : x ∈ domain) :
    Integrable (fun y => ‖x-y‖⁻¹) μ ∧ (∫ y, ‖x-y‖⁻¹ ∂μ) ≤ mass := by
  obtain ⟨hi,he⟩ := shifted x
  have ha : (fun y => singular (y-x)) =ᵐ[μ] (fun y => ‖x-y‖⁻¹) := by
    filter_upwards [domain_ae] with y hy using disk_distance hx hy
  refine ⟨hi.restrict.congr ha,?_⟩
  rw [← integral_congr_ae ha]
  exact (setIntegral_le_integral hi (Eventually.of_forall (fun y => singular_pos (y-x)))).trans_eq he

#print axioms ball_meas
#print axioms ball_bound
#print axioms trunc_meas
#print axioms singular_meas
#print axioms trunc_pos
#print axioms singular_pos
#print axioms inside
#print axioms trunc_scaled
#print axioms trunc_integrable
#print axioms trunc_step
#print axioms trunc_total
#print axioms singular_integrable
#print axioms mass_nonneg
#print axioms shifted
#print axioms disk_distance
#print axioms inverse_distance

end Helmholtz.Optimality.AngularParity.Disk
end
