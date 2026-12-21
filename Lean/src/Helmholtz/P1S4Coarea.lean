import Helmholtz.ShortSymbol

/-! Lemma 4.4, lines 965–985 and 1034–1040, C. On the common
energy shell in dimension two the coarea denominator is independent
of the integration momentum. In particular, there is no singular
transition when the two coefficients coincide. -/
noncomputable section
open Set Helmholtz.Data Helmholtz.ShortSymbol
namespace Helmholtz.P1S4Coarea

theorem norm_identity {m n : ℝ} (hm : 0 < m) (hn : 0 < n)
    (ξ η : Plane) (he : ‖ξ‖^2 / m = ‖η‖^2 / n) :
    ‖(2/m) • ξ + (2/n) • η‖^2 * (m*n) = 4 * ‖ξ+η‖^2 := by
  rw [norm_add_sq_real,norm_add_sq_real,norm_smul,norm_smul,
    Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    real_inner_smul_left,real_inner_smul_right]
  rw [mul_pow,mul_pow]
  have h₁ : ‖ξ‖^2 * n = ‖η‖^2 * m := (div_eq_div_iff hm.ne' hn.ne').mp he
  have h₂ : (2/m)^2 * ‖ξ‖^2 * (m*n) = 4*‖η‖^2 := by
    field_simp
    linarith only [h₁]
  have h₃ : (2/n)^2 * ‖η‖^2 * (m*n) = 4*‖ξ‖^2 := by
    field_simp
    linarith only [h₁]
  have h₄ : 2 * (2/m * (2/n * inner ℝ ξ η)) * (m*n) = 8 * inner ℝ ξ η := by
    field_simp
    ring
  linarith only [h₂,h₃,h₄]

theorem jac_identity {m n : Plane → ℝ} {x ζ ξ : Plane}
    (hm : 0 < m x) (hn : 0 < n x) (he : ξ ∈ common m n x ζ) :
    jac m n x ζ ξ = 2 * ‖ζ‖ / Real.sqrt (m x * n x) := by
  have h := norm_identity hm hn ξ (ζ-ξ) he
  rw [add_sub_cancel] at h
  apply (sq_eq_sq₀ (show 0 ≤ jac m n x ζ ξ from norm_nonneg _) (by positivity)).mp
  rw [div_pow,Real.sq_sqrt (by positivity),eq_div_iff (by positivity),mul_pow]
  exact h.trans (by norm_num)

def dir (ξ : Plane) : Plane := ‖ξ‖⁻¹ • ξ

theorem avoid_zero {ξ η : Plane} {l c : ℝ} (hl : 0 < l) (hc : 0 < c)
    (h₁ : l ≤ ‖ξ‖) (h₂ : l ≤ ‖η‖) (hang : c ≤ ‖dir ξ + dir η‖) :
    l*c ≤ ‖ξ+η‖ := by
  have unit (v : Plane) (hv : l ≤ ‖v‖) : ‖dir v‖ = 1 := by
    have hp := hl.trans_le hv
    rw [dir,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  have h := angular_separation hl hc h₁ h₂ (unit _ h₁) (unit _ h₂) hang
  rwa [dir,dir,smul_inv_smul₀ (hl.trans_le h₁).ne',
    smul_inv_smul₀ (hl.trans_le h₂).ne'] at h

theorem positive {m n : Plane → ℝ} {x ζ ξ : Plane} {l c D : ℝ}
    (hm : 0 < m x) (hn : 0 < n x) (h₁ : m x ≤ D) (h₂ : n x ≤ D)
    (hl : 0 < l) (hc : 0 < c) (hξ : l ≤ ‖ξ‖) (hη : l ≤ ‖ζ-ξ‖)
    (hang : c ≤ ‖dir ξ + dir (ζ-ξ)‖) (he : ξ ∈ common m n x ζ) :
    2*(l*c)/D ≤ jac m n x ζ ξ := by
  have h := avoid_zero hl hc hξ hη hang
  rw [add_sub_cancel] at h
  have hd := hm.trans_le h₁
  have hs : Real.sqrt (m x*n x) ≤ D := by
    apply Real.sqrt_le_iff.mpr
    rw [sq]
    exact ⟨hd.le,mul_le_mul h₁ h₂ hn.le hd.le⟩
  rw [jac_identity hm hn he]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h (by positivity))
    (by positivity) hs

#print axioms norm_identity
#print axioms jac_identity
#print axioms avoid_zero
#print axioms positive
end Helmholtz.P1S4Coarea
end
