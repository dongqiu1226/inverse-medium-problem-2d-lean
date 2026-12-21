import GeStationaryWeightedUpper

/-!
Lemma 5.7, lines 1850–1861. Classification C.
One constant dominates both coefficients with the same 32π
normalization, independently of the frequency and of the tests.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real ComplexConjugate

def commonFactor (E G : ℝ) := (32*π)*(1+E+Real.sqrt G)

theorem factor_bounds {E G : ℝ} (he : 0 ≤ E) :
    0 < commonFactor E G ∧ 32*π ≤ commonFactor E G ∧
      (32*π)*E ≤ commonFactor E G ∧
      (32*π)*Real.sqrt G ≤ commonFactor E G := by
  have hg := Real.sqrt_nonneg G
  have hp : 0 < 32*π := by positivity
  unfold commonFactor
  refine ⟨by positivity,le_mul_of_one_le_right hp.le (by linarith),
    mul_le_mul_of_nonneg_left (by linarith) hp.le,
    mul_le_mul_of_nonneg_left (by linarith) hp.le⟩

theorem scale_upper {E G u z v k : ℝ} (he : 0 ≤ E) (hk : 0 < k)
    (h : u ≤ z^2+E/k*v^2) :
    32*π*u ≤ commonFactor E G*(z^2+k⁻¹*v^2) := by
  have hh := factor_bounds (G := G) he
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 32*π)).trans
  have h₀ := mul_le_mul_of_nonneg_right hh.2.1 (sq_nonneg z)
  have h₁ := mul_le_mul_of_nonneg_right hh.2.2.1
    (mul_nonneg (inv_pos.mpr hk).le (sq_nonneg v))
  rw [div_eq_mul_inv]
  linarith only [h₀,h₁]

theorem scale_test {E G u z v w k M : ℝ} (he : 0 ≤ E) (hG : 0 ≤ G)
    (hk : 0 < k) (hz : 0 ≤ z) (hm : 0 ≤ M) (hw : 0 ≤ w)
    (h : |(32*π)⁻¹*u| ≤ z*Real.sqrt (G*v)+E/k*M*w) :
    |u| ≤ commonFactor E G*z*Real.sqrt v + commonFactor E G*k⁻¹*M*w := by
  have hh := factor_bounds (G := G) he
  have hp : 0 < 32*π := by positivity
  rw [abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp] at h
  rw [Real.sqrt_mul hG] at h
  refine h.trans ?_
  have h₀ := mul_le_mul_of_nonneg_right hh.2.2.2
    (mul_nonneg hz (Real.sqrt_nonneg v))
  have h₁ := mul_le_mul_of_nonneg_right hh.2.2.1
    (mul_nonneg (mul_nonneg (inv_pos.mpr hk).le hm) hw)
  rw [div_eq_mul_inv]
  linarith only [h₀,h₁]

#print axioms factor_bounds
#print axioms scale_upper
#print axioms scale_test
end Helmholtz.Paper.Stationary
end
