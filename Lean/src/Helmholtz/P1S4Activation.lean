import Helmholtz.P1S4Route

/-! Lemma 4.7, C. Fixed shrinking scales, chosen before the
order of smallness. The cutoff family can grow at most as h⁻². -/
noncomputable section
open Set Filter Topology MeasureTheory Helmholtz.Data Helmholtz.P1S4Mode Helmholtz.P1Path
open scoped SchwartzMap Real
namespace Helmholtz.P1S4Mask

theorem activation (β : 𝓢(Plane,ℂ)) {p : Phase} {ρ d : ℝ} (hd : 0 < d)
    (hs : ∀ ξ, β ξ ≠ 0 → ‖p.2-ξ‖ ≤ ρ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ N : ℕ, ∃ D : ℝ, 0 < D ∧
      ∀ h > 0, h ≤ 1 → ∀ U G : ℝ, A*(h^2)⁻¹ ≤ U → D*h^N ≤ G →
        Gate h ρ d U G p (mask β h) := by
  obtain ⟨C,_,h₁⟩ := β.decay 0 0
  let B := ((2*π)^2)⁻¹ * ∫ ξ, ‖β ξ‖
  let A := max 1 (max C B)
  have hA : 1 ≤ A := le_max_left _ _
  refine ⟨A,hA,?_⟩
  intro N
  obtain ⟨D,hD,h₂⟩ := row_decay β hd N
  refine ⟨D,hD,?_⟩
  intro h hh hone U G hu hg
  refine ⟨⟨(mass hh β).1,?_,?_,row_continuous β hh⟩,spectrum β hs h,?_⟩
  · intro ξ
    have he : ‖mask β h ξ‖ ≤ C := by simpa [mask] using h₁ ((2*π*h) • ξ)
    have hi : 1 ≤ (h^2)⁻¹ := one_le_inv₀ (by positivity) |>.mpr (pow_le_one₀ hh.le hone)
    exact (he.trans ((le_max_left C B).trans (le_max_right _ _))).trans
      ((le_mul_of_one_le_right (zero_le_one.trans hA) hi).trans hu)
  · rw [(mass hh β).2]
    exact (mul_le_mul_of_nonneg_right
      ((le_max_right C B).trans (le_max_right _ _)) (by positivity)).trans hu
  intro x y hx
  exact le_of_not_gt fun hxy => hx.not_ge ((h₂ h hh x y hxy.le).trans hg)

theorem power {h A B : ℝ} {p : ℕ} (hh : 0 < h) (hone : h ≤ 1)
    (hp : 2 ≤ p) (ha : 0 ≤ A) (hab : A ≤ B) :
    A*(h^2)⁻¹ ≤ B*(h^p)⁻¹ := by
  have h₁ : h^p ≤ h^2 := pow_le_pow_of_le_one hh.le hone hp
  exact mul_le_mul hab ((inv_le_inv₀ (by positivity) (by positivity)).mpr h₁)
    (by positivity) (ha.trans hab)

theorem rescale {h A D : ℝ} (hh : 0 < h) (p N : ℕ) :
    (A*(h^p)⁻¹)^5 = A^5*(h^(5*p))⁻¹ ∧
    (A*(h^p)⁻¹)^4 * (D*h^(N+4*p)) = (A^4*D)*h^N := by
  constructor
  · rw [mul_pow,inv_pow,mul_comm 5 p,pow_mul]
  · rw [pow_add,mul_comm 4 p,pow_mul,mul_pow]
    field_simp

#print axioms activation
#print axioms power
#print axioms rescale
end Helmholtz.P1S4Mask
end
