import ScNestedWindow

/-!
Lemma 4.7, lines 1119–1123. Identify the individual
angular measurements of the Hilbert-space map. Pointwise
evaluation on an L² class is used only almost everywhere.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open ContinuousLinearMap


def rowIntegral (F : Signal) (K : Plane × ℝ → TwoAngles) (E : ℝ) :=
  ∫ x : Plane, F x • K (x,E)

variable {a b D : ℝ} {K : Plane × ℝ → TwoAngles} {F : Signal}

theorem data_l1 (u : BandData a b) :
    Integrable (fun E ↦ u E) (bandMeasure a b) := by
  letI := finite_band a b
  exact (Lp.memLp u).integrable (by norm_num)

theorem cutoff_l1 {S : Set Plane} (hs : IsCompact S) (F : Signal)
    (hF : ∀ᵐ x ∂(volume : Measure Plane), x ∉ S → F x = 0) :
    Integrable (fun x ↦ F x) := by
  classical
  have hi : Integrable (S.indicator (fun _ ↦ (1:ℝ))) :=
    (integrable_indicator_iff hs.measurableSet).mpr
      (continuous_const.continuousOn.integrableOn_compact hs)
  refine ((Lp.memLp F).norm.integrable_sq.add hi).mono' (Lp.memLp F).aestronglyMeasurable ?_
  filter_upwards [hF] with x hx
  by_cases h : x ∈ S
  · rw [Pi.add_apply,indicator_of_mem h]
    nlinarith [sq_nonneg (‖F x‖-1)]
  simp [hx h,h]

theorem energy_row_integrable (hf : Integrable (fun x ↦ F x))
    (hc : Continuous K) (hb : ∀ z, ‖K z‖ ≤ D) (E : ℝ) :
    Integrable (fun x : Plane ↦ F x • K (x,E)) ∧
    ‖rowIntegral F K E‖ ≤ (∫ x, ‖F x‖) * D := by
  have hm : AEStronglyMeasurable (fun x : Plane ↦ K (x,E)) volume :=
    (hc.comp (continuous_id.prodMk (show Continuous (fun _ : Plane ↦ E)
      from continuous_const))).aestronglyMeasurable
  have hi := hf.norm.mul_const D
  have he (x : Plane) : ‖F x • K (x,E)‖ ≤ ‖F x‖*D := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  have hg : Integrable (fun x : Plane ↦ F x • K (x,E)) :=
    hi.mono' (hf.aestronglyMeasurable.smul hm) (Eventually.of_forall he)
  refine ⟨hg,(norm_integral_le_integral_norm _).trans ?_⟩
  rw [← integral_mul_const]
  exact integral_mono hg.norm hi he

theorem lift_integral (a b : ℝ) (hf : Integrable (fun x ↦ F x))
    (hc : Continuous K) (hb : ∀ z, ‖K z‖ ≤ D) :
    ∃ Y : BandData a b, (Y : ℝ → TwoAngles) =ᵐ[bandMeasure a b] rowIntegral F K := by
  letI := finite_band a b
  have hm : StronglyMeasurable (fun p : Plane × ℝ ↦ F p.1 • K p) :=
    ((Lp.stronglyMeasurable F).comp_measurable measurable_fst).smul hc.stronglyMeasurable
  have hY : StronglyMeasurable (rowIntegral F K) := hm.integral_prod_left'
  have hu : MemLp (rowIntegral F K) 2 (bandMeasure a b) := by
    rw [memLp_two_iff_integrable_sq_norm hY.aestronglyMeasurable]
    have hB : Integrable (fun _ : ℝ ↦ ((∫ x, ‖F x‖) * D)^2) (bandMeasure a b) :=
      integrable_const _
    refine hB.mono' (hY.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards with E
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (energy_row_integrable hf hc hb E).2 2
  exact ⟨hu.toLp _,hu.coeFn_toLp⟩


theorem pair_fubini (hf : Integrable (fun x ↦ F x)) (hc : Continuous K)
    (hb : ∀ z, ‖K z‖ ≤ D) (u : BandData a b) :
    (∫ x : Plane, (∫ E, inner ℂ (u E) (K (x,E)) ∂bandMeasure a b) * F x) =
      ∫ E, inner ℂ (u E) (rowIntegral F K E) ∂bandMeasure a b := by
  letI := finite_band a b
  let G (z : Plane × ℝ) := inner ℂ (u z.2) (F z.1 • K z)
  have hm : StronglyMeasurable G :=
    ((Lp.stronglyMeasurable u).comp_measurable measurable_snd).inner
      (((Lp.stronglyMeasurable F).comp_measurable measurable_fst).smul hc.stronglyMeasurable)
  have hi : Integrable G ((volume : Measure Plane).prod (bandMeasure a b)) := by
    refine ((hf.norm.mul_prod (data_l1 u).norm).mul_const D).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards with z
    unfold G
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_smul,← mul_assoc,mul_comm ‖u z.2‖]
    exact mul_le_mul_of_nonneg_left (hb _) (by positivity)
  calc
    _ = ∫ x : Plane, ∫ E, G (x,E) ∂bandMeasure a b := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [G,inner_smul_right,integral_const_mul]
      rw [mul_comm]
    _ = ∫ E, ∫ x : Plane, G (x,E) ∂volume ∂bandMeasure a b :=
      integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with E
      exact (((innerSL ℂ (u E)).restrictScalars ℝ).integral_comp_comm
        (energy_row_integrable hf hc hb E).1)

theorem measured_values {χ : ℝ → ℝ} {R : FieldPair} {M : Signal →L[ℂ] BandData a b}
    (hm : measuresRows χ R M) (hf : Integrable (fun x ↦ F x))
    (hc : Continuous (bandProfile χ R)) (hb : ∀ z, ‖bandProfile χ R z‖ ≤ D) :
    (M F : ℝ → TwoAngles) =ᵐ[bandMeasure a b] rowIntegral F (bandProfile χ R) := by
  obtain ⟨Y,hY⟩ := lift_integral a b hf hc hb
  have he (u : BandData a b) : inner ℂ u (M F) = inner ℂ u Y := by
    rw [weak_measurement hm,pair_fubini hf hc hb,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hY] with E hE
    rw [hE]
  have hv : M F = Y := by
    apply sub_eq_zero.mp
    refine (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
    rw [inner_sub_right,he,sub_self]
  rwa [hv]

#print axioms data_l1
#print axioms cutoff_l1
#print axioms energy_row_integrable
#print axioms lift_integral
#print axioms pair_fubini
#print axioms measured_values

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
