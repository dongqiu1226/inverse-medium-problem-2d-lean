import HourAArc

/-!
Lower bound for the exact symbols of the short pieces. The weight in
the physical input cancels both masses in the normal Jacobian on the
common energy curve. Consequently the only denominator in the weighted
integral on the arc is 2‖ζ‖. This is the full Hausdorff integral in
the definition of ShortSymbol.principal.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc
open MeasureTheory Set EqualEnergy
open Helmholtz.ShortSymbol
open scoped ENNReal Real

variable {N : ℕ} {m n : Plane → ℝ} {B D : Fin N → Symbol} {χ : ℝ → ℝ}
  {x z ξ : Plane} {l u d r R c : ℝ}

def inputWeight (m n : Plane → ℝ) (x : Plane) := (Real.sqrt (m x*n x))⁻¹

def massSymbol (m n : Plane → ℝ) (B D : Fin N → Symbol) (χ : ℝ → ℝ)
    (x z : Plane) := ∑ j, principal m n (B j) (D j) χ x z

def numerator (B D : Fin N → Symbol) (χ : ℝ → ℝ) (x : Plane)
    (a b : ℝ) (y v : Plane) :=
  ∑ j, B j x y * D j x v * χ (‖y‖^2/a) * χ (‖v‖^2/b)

def combined (m n : Plane → ℝ) (B D : Fin N → Symbol) (χ : ℝ → ℝ)
    (x z ξ : Plane) :=
  (∑ j, density m n (B j) (D j) χ x z ξ) * inputWeight m n x

theorem jacobian_exact (hm : 0 < m x) (hn : 0 < n x)
    (he : ξ ∈ common m n x z) :
    jac m n x z ξ * Real.sqrt (m x*n x) = 2*‖z‖ := by
  have h := normal_on_level hm hn (x := ξ) (y := z-ξ) he
  rw [show ξ + (z-ξ) = z by abel] at h
  change jac m n x z ξ ^ 2 = _ at h
  apply (sq_eq_sq₀ (by unfold jac; positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),h,div_mul_cancel₀ _ (by positivity)]
  ring

theorem on_curve (hm : 0 < m x) (hn : 0 < n x) (he : ξ ∈ common m n x z)
    (B D : Fin N → Symbol) (χ : ℝ → ℝ) :
    combined m n B D χ x z ξ = numerator B D χ x (m x) (n x) ξ (z-ξ)/(2*‖z‖) := by
  unfold combined numerator density energy inputWeight
  rw [← Finset.sum_div,← div_eq_mul_inv,div_div]
  rw [jacobian_exact hm hn he]

theorem combined_nonneg (hB : ∀ j x y, 0 ≤ B j x y) (hD : ∀ j x y, 0 ≤ D j x y)
    (hχ : ∀ t, 0 ≤ χ t) (m n : Plane → ℝ) (x z ξ : Plane) :
    0 ≤ combined m n B D χ x z ξ := by
  refine mul_nonneg (Finset.sum_nonneg ?_) (by unfold inputWeight; positivity)
  intro j _
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (hB _ _ _) (hD _ _ _)) (hχ _)) (hχ _)) (norm_nonneg _)

theorem combined_integral (h : ∀ j, RegularLevel m n (B j) (D j) χ)
    (x z : Plane) :
    IntegrableOn (combined m n B D χ x z) (common m n x z) lengthMeasure ∧
    massSymbol m n B D χ x z * inputWeight m n x =
      ((2*π)^2)⁻¹ * ∫ ξ in common m n x z, combined m n B D χ x z ξ ∂lengthMeasure := by
  have hi (i : Fin N) := (h i).2 x z
  refine ⟨(integrable_finsetSum Finset.univ (fun j _ => hi j)).mul_const _,?_⟩
  unfold massSymbol principal combined lengthMeasure
  rw [integral_mul_const,integral_finsetSum _ (fun j _ => hi j),← Finset.mul_sum,mul_assoc]

theorem weighted_lower (hl : 0 < l) (ha : l ≤ m x) (hb : l ≤ n x)
    (hne : |m x-n x| ≤ l/2) (hne' : |m x-n x| ≤ l*d)
    (hr : 0 < r) (hz : r ≤ ‖z‖) (hR : ‖z‖ ≤ R) (hd : 0 < d) (hu : d ≤ 1)
    (hB : ∀ j x y, 0 ≤ B j x y) (hD : ∀ j x y, 0 ≤ D j x y)
    (hχ : ∀ t, 0 ≤ χ t) (hh : ∀ j, RegularLevel m n (B j) (D j) χ)
    (hc : 0 < c) (hp : ∀ y v : Plane, ‖y-midpoint z‖ ≤ 2*d*R →
      ‖v-midpoint z‖ ≤ 2*d*R → c ≤ numerator B D χ x (m x) (n x) y v) :
    ((2*π)^2)⁻¹*(r*d*(c/(2*R))) ≤ massSymbol m n B D χ x z * inputWeight m n x := by
  obtain ⟨hi,he⟩ := combined_integral hh x z
  rw [he]
  have h₁ := hr.trans_le hz
  have h₂ := h₁.trans_le hR
  refine mul_le_mul_of_nonneg_left (integrate_arc hl ha hb hne hr hz hR hd hu
    (by positivity : 0 ≤ c/(2*R)) hi (combined_nonneg hB hD hχ m n x z) ?_) (by positivity)
  intro t ht
  have ht' := (abs_of_nonneg ht.1).le.trans ht.2
  have hz' : curve (m x) (n x) z t ∈ common m n x z :=
    branch_level hl ha hb hne (ht'.trans hu) z
  refine ⟨hz',?_⟩
  obtain ⟨hs,hs'⟩ := near_mid hl ha hb hne hne' hd.le hu ht' hR
  rw [on_curve (hl.trans_le ha) (hl.trans_le hb) hz']
  have hh' := hp _ _ hs hs'
  exact div_le_div₀ (hc.le.trans hh') hh' (by positivity)
    (mul_le_mul_of_nonneg_left hR (by norm_num))

end Helmholtz.Nontrapping.ShellGain.Arc
end
