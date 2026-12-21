import ScPairLeak

/-!
Manuscript lines 1172 and 1187, 1240–1245.
The L¹ spectral norm after a planar frequency cutoff
costs h⁻¹, measured against actual L² input.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


def bandArea (R : ℝ) := R*Real.sqrt diskArea

variable {B R h : ℝ} {β : Plane → ℝ}

theorem closed_area (hR : 0 ≤ R) :
    area (Metric.closedBall (0:Plane) R) = bandArea R ^ 2 := by
  have hd : 0 ≤ diskArea := ENNReal.toReal_nonneg
  rw [area,Measure.addHaar_closedBall _ _ hR,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hR _),bandArea,mul_pow,Real.sq_sqrt hd]
  simp [diskArea,Plane]

theorem disk_square (hb : 0 ≤ B) (hR : 0 ≤ R) :
    boundedRow (diskMajorant B R) ∧
      (∫ ξ, ‖diskMajorant B R ξ‖^2) ≤ (B*bandArea R)^2 := by
  let S := Metric.closedBall (0:Plane) R
  have hm : MeasurableSet S := measurableSet_closedBall
  have he : (fun ξ ↦ ‖diskMajorant B R ξ‖^2) = diskMajorant (B^2) R := by
    funext ξ
    by_cases h : ξ ∈ S
    · change ‖S.indicator (fun _ ↦ B) ξ‖^2 = S.indicator (fun _ ↦ B^2) ξ
      rw [indicator_of_mem h,indicator_of_mem h,Real.norm_eq_abs,sq_abs]
    change ‖S.indicator (fun _ ↦ B) ξ‖^2 = S.indicator (fun _ ↦ B^2) ξ
    simp [h]
  have hI := disk_integrable B R
  constructor
  · exact ⟨hI.aestronglyMeasurable,he.symm ▸ disk_integrable _ _⟩
  change (∫ ξ, (fun y ↦ ‖diskMajorant B R y‖^2) ξ) ≤ _
  rw [he,mul_pow,← closed_area hR]
  apply le_of_eq
  unfold diskMajorant area
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_comm]
  rfl

theorem scaled_location (hh : 0 < h) {ξ : Plane} (he : ‖scaled h ξ‖ ≤ R) :
    ‖ξ‖ ≤ R/h := by
  rw [scaled,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)] at he
  rw [le_div_iff₀ hh,mul_comm]
  refine le_trans ?_ he
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three])

theorem spectral_mass (hh : 0 < h) (hb : 0 ≤ B) (hR : 0 ≤ R)
    (hc : Continuous β) (hk : HasCompactSupport β) (hu : ∀ ξ, |β ξ| ≤ B)
    (hs : ∀ ξ, R < ‖ξ‖ → β ξ = 0) (u : Signal) :
    (∫ ξ, ‖filterSpectrum β h u ξ‖) ≤ B*bandArea R*h⁻¹*‖u‖ := by
  obtain ⟨hd,hv⟩ := disk_square hb (show 0 ≤ R/h by positivity)
  have ht : boundedRow (fun ξ ↦ physicalFrame u ξ) :=
    ⟨(Lp.memLp _).aestronglyMeasurable,(Lp.memLp _).norm.integrable_sq⟩
  obtain ⟨hi,hm⟩ := row_cauchy hd ht
    (by unfold bandArea; positivity : 0 ≤ B*bandArea (R/h))
    (norm_nonneg u) hv (signal_sq_mass u).ge
  refine (integral_mono (spectrum_of_test hh hc hk u).norm hi ?_).trans (hm.trans_eq ?_)
  · intro ξ
    dsimp only [filterSpectrum]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    by_cases hx : ‖scaled h ξ‖ ≤ R
    · have hx' : ξ ∈ Metric.closedBall (0:Plane) (R/h) := by
        simpa [Metric.mem_closedBall] using scaled_location hh hx
      rw [diskMajorant,indicator_of_mem hx',Real.norm_eq_abs,abs_of_nonneg hb]
      exact hu _
    rw [hs _ (lt_of_not_ge hx),abs_zero]
    exact norm_nonneg _
  unfold bandArea
  rw [div_eq_mul_inv]
  ring

#print axioms closed_area
#print axioms disk_square
#print axioms scaled_location
#print axioms spectral_mass

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
