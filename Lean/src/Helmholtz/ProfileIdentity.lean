import Helmholtz.SpectralRates
import Helmholtz.Profiles

/-! Line 666. Identify the Fourier transform of the disk contrast used
in Proposition 3.3 with the full-plane profile used in Theorem 1.1.
No density argument or extension of the trial fields is required. -/
noncomputable section
open MeasureTheory Metric Helmholtz.Data Helmholtz.Continuation
open scoped ComplexConjugate

namespace Helmholtz.Nontrapping

def diskContrast (a z : Medium) (x : ℂ) : ℂ := mediumDifference a z (chart.symm x)

theorem zero_off_disk (a z : Medium) {x : ℂ} (hx : x ∉ ball (0 : ℂ) 1) :
    diskContrast a z x = 0 := by
  have h : 1 ≤ ‖chart.symm x‖ := by
    rw [chart.symm.norm_map]
    simpa only [mem_ball, dist_zero_right, not_lt] using hx
  simp [diskContrast, mediumDifference, a.exterior _ h, z.exterior _ h]

theorem disk_integrable (a z : Medium) :
    IntegrableOn (diskContrast a z) (ball (0 : ℂ) 1) :=
  ((MeasureTheory.integrable_comp chart.symm (mediumDifference a z)).mpr
    (difference_integrable a z)).integrableOn

theorem angular_inner (ξ : ℂ) (x : Plane) :
    inner ℝ x (chart.symm ξ) = (conj ξ * chart x).re := by
  rw [real_inner_comm, ← chart.inner_map_map (chart.symm ξ) x,
    chart.apply_symm_apply, Complex.inner, mul_comm]

theorem disk_profile (a z : Medium) :
    angularFourier (diskContrast a z) = mediumProfile a z := by
  funext ξ
  let g : ℂ → ℂ := fun x =>
    Complex.exp (-Complex.I * ((conj ξ * x).re : ℂ)) * diskContrast a z x
  have he : (∫ x in ball (0 : ℂ) 1, g x) = ∫ x, g x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [g, zero_off_disk a z hx]
  change (2 * Real.pi : ℂ)⁻¹ * (∫ x in ball (0 : ℂ) 1, g x) = mediumProfile a z ξ
  have hturn : (↑(turn⁻¹) : ℂ) = (2 * Real.pi : ℂ)⁻¹ := by
    simp [turn]
  rw [he, ← MeasureTheory.integral_comp chart g, profile_integral, Complex.real_smul, hturn]
  apply congrArg ((2 * Real.pi : ℂ)⁻¹ * ·)
  apply integral_congr_ae
  filter_upwards with x
  simp only [g, diskContrast, chart.symm_apply_apply, angular_inner, Complex.ofReal_neg,
    smul_eq_mul]
  have hphase (t : ℂ) : -Complex.I * t = -t * Complex.I := by ring
  rw [hphase]

/-- The half-ball has the same weight and contains no residual 2π factor. -/
theorem disk_half_ball (a z : Medium) (R : ℝ) :
    halfBall (angularFourier (diskContrast a z)) R = halfBall (mediumProfile a z) R := by
  rw [disk_profile]

#print axioms zero_off_disk
#print axioms disk_integrable
#print axioms angular_inner
#print axioms disk_profile
#print axioms disk_half_ball

end Helmholtz.Nontrapping
end
