import CoTransportMollifier

/-! Paper 1524–1525. The commutator is expanded at the variable Y(y).
Only Y and Yb are differentiated, never Db along a transverse vector. -/
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ENNReal ComplexConjugate
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration Helmholtz.Concentration.Virial

variable {w b : ScalarField} {Y : Velocity} {x y : Plane} {ε A : ℝ}

def transportCost (A : ℝ) := A*A+A

theorem commutator_increment (ha : 0 ≤ A) (hb : TransportData Y b x ε A)
    (hy : ‖y-x‖ ≤ ε) :
    |fderiv ℝ b y (Y x) - fderiv ℝ b x (Y x)| ≤ transportCost A * ε := by
  obtain ⟨_,hd,_,_,hv,ht⟩ := hb.2.2 y hy
  have he : fderiv ℝ b y (Y x) - fderiv ℝ b x (Y x) =
      fderiv ℝ b y (Y x - Y y) + (transport Y b y - transport Y b x) := by
    unfold transport
    rw [map_sub]
    ring
  have hv' : ‖Y x - Y y‖ ≤ A*‖y-x‖ := by rwa [norm_sub_rev]
  rw [he]
  refine (abs_add_le _ _).trans ?_
  have hv₀ := ((fderiv ℝ b y).le_opNorm (Y x - Y y)).trans
    (mul_le_mul hd hv' (norm_nonneg _) ha)
  rw [Real.norm_eq_abs] at hv₀
  refine (add_le_add hv₀ ht).trans ?_
  rw [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_left hy (add_nonneg (mul_nonneg ha ha) ha)

theorem derivative_estimate (hw : LocalWeight w 1) (hs : ContDiff ℝ ∞ w)
    {f : Plane → ℝ} (hf : Continuous f) {D : ℝ} (hd : 0 ≤ D)
    (hb : ∀ z, ‖z‖ ≤ 1 → |f z| ≤ D) (u : Plane) :
    |∫ z : Plane, fderiv ℝ w z u * f z| ≤ derivativeMass w * ‖u‖ * D := by
  let g := fun z ↦ ‖fderiv ℝ w z‖ * ‖u‖ * D
  have hg : Integrable g volume := ((derivative_integrable hw hs).mul_const _).mul_const _
  have hc : Continuous (fun z ↦ fderiv ℝ w z u * f z) :=
    ((hs.continuous_fderiv (by simp)).clm_apply continuous_const).mul hf
  have hdom (z : Plane) : ‖fderiv ℝ w z u * f z‖ ≤ g z := by
    by_cases hz : ‖z‖ ≤ 1
    · rw [norm_mul,Real.norm_eq_abs (f z)]
      exact mul_le_mul ((fderiv ℝ w z).le_opNorm u) (hb z hz) (abs_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    simp [g,derivative_supported hw (lt_of_not_ge hz)]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi := hg.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall hdom)
  have h := integral_mono hi.norm hg hdom
  simpa only [g,derivativeMass,integral_mul_const] using h

#print axioms commutator_increment
#print axioms derivative_estimate
end Helmholtz.Paper.WKB
end
