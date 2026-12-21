import Helmholtz.P1S6Symmetry

/-! Section 6. Uniform norm bounds for the Fourier right-hand side and reflected data. -/
noncomputable section
open scoped ContDiff Real
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

variable {ψ : ℝ → ℂ} {w : ℝ × ℝ → ℂ} {B : ℝ}

theorem Patch.row_rhs (hw : Patch w) (q ξ : ℝ) (hψ : Test ψ) :
    mass (op q ξ (row ξ ψ w)) ≤
      4 * mass (row ξ ψ (helm q w)) + 16*ξ^2*mass (row ξ (deriv ψ) w) +
        2*mass (row ξ (deriv (deriv ψ)) w) := by
  have ha := (hw.helm_test q).row_test ξ hψ
  have hb := hw.row_test ξ hψ.d
  have hc := hw.row_test ξ hψ.d.d
  have h₁ := ((ha.mul_const (-1)).sub (hb.mul_const (2*Complex.I*ξ))).mass_add hc
  have h₂ := (ha.mul_const (-1)).mass_sub (hb.mul_const (2*Complex.I*ξ))
  rw [mass_scale,mass_scale,norm_neg,norm_one,norm_mul,norm_mul,
    Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs] at h₂
  norm_num at h₂
  simp only [neg_one_mul] at h₁ h₂
  rw [funext (hw.row_helm q ξ hψ)]
  linarith

theorem Patch.row_delta (hw : Patch w) (q ξ : ℝ) (hψ : Test ψ) :
    row ξ ψ (delta q w) = fun y => row ξ ψ (travel π w) (-y) - phase q * row ξ ψ w y := by
  funext y
  unfold row delta
  rw [slice_sub ξ hψ ((hw.travel_patch π).flip_patch.lineX y).smooth.continuous
    (g:=fun x => phase q*w (x,y)) (continuous_const.mul (hw.lineX y).smooth.continuous),
    slice_scale]
  rfl

theorem Test.reflected (hf : Test ψ) : Test (fun y => ψ (-y)) := by
  refine ⟨hf.smooth.comp contDiff_id.neg,?_⟩
  apply HasCompactSupport.of_support_subset_isCompact
    ((show IsCompact (tsupport ψ) from hf.compact).image continuous_neg)
  exact fun x hx => ⟨-x,subset_tsupport _ hx,neg_neg x⟩

theorem Patch.delta_mass (hw : Patch w) (q ξ : ℝ) (hψ : Test ψ)
    (hs : ∀ t ∈ Icc (0:ℝ) π, mass (row ξ ψ (travel t w)) ≤ B) :
    mass (row ξ ψ (delta q w)) ≤ 4*B := by
  have ha := ((hw.travel_patch π).row_test ξ hψ).reflected
  have hb := (hw.row_test ξ hψ).mul_const (phase q)
  have h₁ := ha.mass_sub hb
  rw [mass_flip,mass_scale,phase_norm] at h₁
  have h₂ := hs 0 (left_mem_Icc.mpr Real.pi_pos.le)
  rw [show travel 0 w = w by funext z; simp [travel]] at h₂
  rw [hw.row_delta q ξ hψ]
  linarith [hs π (right_mem_Icc.mpr Real.pi_pos.le)]

#print axioms Patch.row_rhs
#print axioms Patch.row_delta
#print axioms Test.reflected
#print axioms Patch.delta_mass
end Helmholtz.Instability.P1Strip
