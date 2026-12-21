import HourDData
import WFA2Band

/-! Section 3. The two versions of the unitary Fourier integral are
identified before taking ball or negative Sobolev norms. The equality on
closed balls holds also for zero or negative radii. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Real
open Helmholtz.Data Helmholtz.Nontrapping Helmholtz.Continuation
open Helmholtz.Direct.Comparison (X negative)
open Helmholtz.Concentration (hat)
open Helmholtz.Concentration.Shortening.Rounding.Trace (powerEnergy)
namespace Helmholtz.HourD
local notation "Pt" => Helmholtz.Data.Plane

theorem profile_eq (n m : Medium) (ξ : Pt) :
    mediumProfile n m (chart ξ) = hat (Direct.Comparison.contrast n.n m.n) ξ := by
  rw [profile_integral,chart.symm_apply_apply,Complex.real_smul,Complex.ofReal_inv,hat]
  apply congrArg (((2*π:ℝ):ℂ)⁻¹ * ·)
  apply integral_congr_ae
  filter_upwards with x
  simp only [smul_eq_mul,mediumDifference,Complex.ofRealCLM_apply,Complex.ofReal_sub,
    Direct.Comparison.contrast,Complex.ofReal_neg]
  rw [show -(↑(inner ℝ x ξ):ℂ) * Complex.I = -Complex.I * ↑(inner ℝ x ξ) by ring]

theorem half_eq (n m : Medium) (ξ : Pt) :
    halfEnergy (mediumProfile n m) (chart ξ) =
      powerEnergy (1/2) (Direct.Comparison.contrast n.n m.n) ξ := by
  rw [halfEnergy,powerEnergy,profile_eq,chart.norm_map,Real.sqrt_eq_rpow]

theorem ball_eq (n m : Medium) (R : ℝ) :
    halfBall (mediumProfile n m) R = X n.n m.n (1/2) R := by
  unfold halfBall X
  apply congrArg Real.sqrt
  rw [← integral_indicator measurableSet_closedBall,← integral_indicator measurableSet_closedBall,
    ← MeasureTheory.integral_comp chart]
  apply integral_congr_ae
  filter_upwards with ξ
  have he : chart ξ ∈ Metric.closedBall (0:ℂ) R ↔ ξ ∈ Metric.closedBall (0:Pt) R := by
    simp [Metric.mem_closedBall]
  by_cases h : ξ ∈ Metric.closedBall (0:Pt) R
  · rw [indicator_of_mem (he.mpr h),indicator_of_mem h,half_eq]
  rw [indicator_of_notMem (fun t => h (he.mp t)),indicator_of_notMem h]

theorem negative_eq (n m : Medium) :
    negativeNorm (mediumProfile n m) = negative n.n m.n := by
  unfold negativeNorm negative
  apply congrArg Real.sqrt
  rw [← MeasureTheory.integral_comp chart]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [negativeDensity,Helmholtz.Nontrapping.weight,density,powerEnergy,profile_eq,chart.norm_map,
    Real.sqrt_eq_rpow,neg_div,Real.rpow_neg (by positivity)]

theorem prior_eq (n m : Medium) (s : ℝ) (ξ : Pt) :
    priorDensity s (mediumProfile n m) (chart ξ) =
      powerEnergy s (Direct.Comparison.contrast n.n m.n) ξ := by
  rw [priorDensity,Helmholtz.Nontrapping.weight,density,powerEnergy,profile_eq,chart.norm_map,Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity),show (1:ℝ)/2 * (2*s) = s by ring]

theorem prior_transfer (n m : Medium) (s : ℝ) :
    Integrable (priorDensity s (mediumProfile n m)) ↔
    Integrable (powerEnergy s (Direct.Comparison.contrast n.n m.n)) := by
  rw [← MeasureTheory.integrable_comp chart]
  exact integrable_congr (ae_of_all _ (prior_eq n m s))

theorem prior_integral (n m : Medium) (s : ℝ) :
    (∫ ξ, priorDensity s (mediumProfile n m) ξ) =
    ∫ ξ, powerEnergy s (Direct.Comparison.contrast n.n m.n) ξ := by
  rw [← MeasureTheory.integral_comp chart]
  exact integral_congr_ae (ae_of_all _ (prior_eq n m s))

#print axioms ball_eq
#print axioms negative_eq
#print axioms prior_integral
end Helmholtz.HourD
end
