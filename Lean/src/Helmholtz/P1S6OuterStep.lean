import Helmholtz.P1S6Mask

/-! Section 6. Quantitative outer-region recurrence for horizontal and vertical windows. -/
noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

variable {ψ χ : ℝ → ℂ} {w : ℝ × ℝ → ℂ} {X A q ξ : ℝ}

theorem mass_le_energy (hX : 1 ≤ X) (u : ℝ → ℂ) : mass u ≤ energy X u :=
  (le_mul_of_one_le_left (mass_nonneg u) hX).trans (le_add_of_nonneg_left (mass_nonneg _))

theorem dmass_le_energy (hX : 1 ≤ X) (u : ℝ → ℂ) : mass (deriv u) ≤ energy X u :=
  le_add_of_nonneg_right (mul_nonneg (by linarith) (mass_nonneg _))

theorem Patch.mask_mass (hw : Patch w) (hψ : Test ψ) (hχ : Test χ)
    (q ξ : ℝ) (hX : 1 ≤ X) :
    mass (row ξ ψ (helm q (mask χ w))) ≤
      4 * mass (row ξ ψ (mask χ (helm q w))) +
      16*energy X (row ξ ψ (mask (deriv χ) w)) +
      2*energy X (row ξ ψ (mask (deriv (deriv χ)) w)) := by
  have ha := ((hw.helm_test q).masked hχ).row_test ξ hψ
  have hb := (hw.masked hχ.d).row_test ξ hψ
  have hc := (hw.masked hχ.d.d).row_test ξ hψ
  have h₁ := (ha.add (hb.d.mul_const 2)).mass_sub hc
  have h₂ := ha.mass_add (hb.d.mul_const 2)
  rw [mass_scale] at h₂
  norm_num at h₂
  rw [hw.mask_row_helm hχ hψ]
  linarith [dmass_le_energy hX (row ξ ψ (mask (deriv χ) w)),
    mass_le_energy hX (row ξ ψ (mask (deriv (deriv χ)) w))]

theorem freq_le_energy (hA : 0 ≤ A) (hξ : ξ^2 ≤ A * X) (u : ℝ → ℂ) :
    ξ^2 * mass u ≤ A * energy X u := by
  unfold energy
  linarith [mul_le_mul_of_nonneg_right hξ (mass_nonneg u),
    mul_nonneg hA (mass_nonneg (deriv u))]

theorem Patch.outer_step (hw : Patch w) (hψ : Test ψ) (hχ : Test χ)
    (hX : 1 ≤ X) (hA : 0 ≤ A) (hξ : ξ^2 ≤ A * X)
    (he : Elliptic q ξ X (tsupport χ)) :
    X * energy X (row ξ ψ (mask χ w)) ≤
      16*mass (row ξ ψ (mask χ (helm q w))) +
      16*A*energy X (row ξ (deriv ψ) (mask χ w)) +
      2*energy X (row ξ (deriv (deriv ψ)) (mask χ w)) +
      64*energy X (row ξ ψ (mask (deriv χ) w)) +
      8*energy X (row ξ ψ (mask (deriv (deriv χ)) w)) := by
  have ht := hw.masked hχ
  have hs : Elliptic q ξ X (Function.support (row ξ ψ (mask χ w))) := by
    rw [row_mask]
    exact fun y hy => he y (subset_tsupport _ (mul_ne_zero_iff.mp hy).1)
  have hh := ((ht.row_test ξ hψ).outer (by linarith : 0 ≤ X) hs).trans (ht.row_rhs q ξ hψ)
  linarith [hw.mask_mass hψ hχ q ξ hX,
    freq_le_energy hA hξ (row ξ (deriv ψ) (mask χ w)),
    mass_le_energy hX (row ξ (deriv (deriv ψ)) (mask χ w))]

#print axioms mass_le_energy
#print axioms dmass_le_energy
#print axioms Patch.mask_mass
#print axioms freq_le_energy
#print axioms Patch.outer_step
end Helmholtz.Instability.P1Strip
