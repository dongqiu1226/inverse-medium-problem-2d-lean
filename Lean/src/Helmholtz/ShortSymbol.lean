import Helmholtz.Interfaces

/-! Lemma 4.4, lines 965–985 and 1003–1010. The measure used in the
coarea formula is 1-dimensional Hausdorff measure on a level set. This
file does not posit any identity between a quantization and a spectral
measure. That analytic step and the derivative bounds are still open. -/
noncomputable section
open Set MeasureTheory Filter Helmholtz.Data
open scoped Topology ContDiff
namespace Helmholtz.ShortSymbol

abbrev Symbol := Plane → Plane → ℝ

def energy (m : Plane → ℝ) (x ξ : Plane) : ℝ := ‖ξ‖ ^ 2 / m x

def velocity (m : Plane → ℝ) (x ξ : Plane) : Plane := (2 / m x) • ξ

def common (m n : Plane → ℝ) (x ζ : Plane) : Set Plane :=
  {ξ | energy m x ξ = energy n x (ζ - ξ)}

def jac (m n : Plane → ℝ) (x ζ ξ : Plane) : ℝ :=
  ‖velocity m x ξ + velocity n x (ζ - ξ)‖

/-- The constraint is the *difference* of the two energies. Differentiating
the second momentum ζ-ξ gives a second minus sign, so the coarea
denominator involves the sum of the velocities, even for unequal speeds. -/
theorem constraint_gradient (m n : Plane → ℝ) (x ζ ξ : Plane) :
    gradient (fun η => energy m x η - energy n x (ζ-η)) ξ =
      velocity m x ξ + velocity n x (ζ-ξ) := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, inner_add_left, velocity, velocity, real_inner_smul_left,
    real_inner_smul_left]
  have hid := hasFDerivAt_id (𝕜 := ℝ) ξ
  have h := (hid.norm_sq.mul_const (m x)⁻¹).sub
    ((hid.const_sub ζ).norm_sq.mul_const (n x)⁻¹)
  have hv := congrArg (fun L : Plane →L[ℝ] ℝ => L v) h.fderiv
  change fderiv ℝ (fun η => ‖η‖ ^ 2 * (m x)⁻¹ - ‖ζ-η‖ ^ 2 * (n x)⁻¹) ξ v = _ at hv
  simp only [id_eq, sub_apply, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply,
    neg_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, inner_neg_right, smul_eq_mul, two_smul] at hv
  simp only [energy, div_eq_mul_inv]
  rw [hv]
  ring

def density (m n : Plane → ℝ) (b d : Symbol) (χ : ℝ → ℝ) (x ζ ξ : Plane) : ℝ :=
  b x ξ * d x (ζ - ξ) * χ (energy m x ξ) * χ (energy n x (ζ - ξ)) / jac m n x ζ ξ

def principal (m n : Plane → ℝ) (b d : Symbol) (χ : ℝ → ℝ) (x ζ : Plane) : ℝ :=
  ((2 * Real.pi) ^ 2)⁻¹ *
    ∫ ξ in common m n x ζ, density m n b d χ x ζ ξ ∂(Measure.hausdorffMeasure 1)

/-- Nondegeneracy and integrability must be checked when using principal. -/
def RegularLevel (m n : Plane → ℝ) (b d : Symbol) (χ : ℝ → ℝ) : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∀ x ζ, ∀ ξ ∈ common m n x ζ,
    b x ξ ≠ 0 → d x (ζ - ξ) ≠ 0 → c ≤ jac m n x ζ ξ) ∧
  ∀ x ζ, IntegrableOn (density m n b d χ x ζ) (common m n x ζ)
    (Measure.hausdorffMeasure 1)

/-- A common angular separation prevents cancellation for unequal speeds. -/
theorem angular_identity {u v : Plane} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖a • u + b • v‖ ^ 2 = (a - b)^2 + a * b * ‖u + v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb, hu, hv,
    real_inner_smul_left, real_inner_smul_right]
  ring

theorem angular_separation {u v : Plane} {a b l c : ℝ} (hl : 0 < l)
    (hc : 0 < c) (ha : l ≤ a) (hb : l ≤ b) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hang : c ≤ ‖u + v‖) : l * c ≤ ‖a • u + b • v‖ := by
  have h₁ : l * l * c ^ 2 ≤ a * b * ‖u + v‖ ^ 2 :=
    mul_le_mul (mul_le_mul ha hb hl.le (hl.le.trans ha))
      (pow_le_pow_left₀ hc.le hang 2) (sq_nonneg _) (mul_nonneg (hl.le.trans ha) (hl.le.trans hb))
  have h₂ := angular_identity (hl.le.trans ha) (hl.le.trans hb) hu hv
  apply (sq_le_sq₀ (mul_pos hl hc).le (norm_nonneg _)).mp
  linarith only [h₁, h₂, sq_nonneg (a - b)]

theorem jac_lower {m n : Plane → ℝ} {x ζ ξ u v : Plane} {a b l c : ℝ}
    (h₁ : velocity m x ξ = a • u) (h₂ : velocity n x (ζ - ξ) = b • v)
    (hl : 0 < l) (hc : 0 < c) (ha : l ≤ a) (hb : l ≤ b)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hang : c ≤ ‖u + v‖) :
    l * c ≤ jac m n x ζ ξ := by
  rw [jac, h₁, h₂]
  exact angular_separation hl hc ha hb hu hv hang

/-- The two time directions in the product lead to the sum of velocities.
This quantitative contradiction applies even when t = 0, provided L > 0. -/
theorem reach_incompatible {x y v₁ v₂ : Plane} {t M A c ε : ℝ}
    (hL : 0 < |t| + ‖x-y‖) (hc : 0 < c)
    (hv : ‖v₁‖ ≤ M) (hang : c ≤ ‖v₁+v₂‖)
    (ht₁ : A * |t| ≤ 1) (ht₂ : 4 * A * |t| ≤ c)
    (hs : 2 * ε ≤ 1) (he : 8 * (2+M) * ε < c)
    (h₁ : ‖x-y - t • v₁‖ ≤ A * |t|^2 + ε * (|t| + ‖x-y‖))
    (h₂ : ‖x-y + t • v₂‖ ≤ A * |t|^2 + ε * (|t| + ‖x-y‖)) : False := by
  refine Geodesics.short_separation hL (abs_nonneg t) ((norm_nonneg _).trans hv)
    hc ht₁ ht₂ hs he ?_ ?_
  · have h := norm_add_le (x-y - t • v₁) (t • v₁)
    rw [sub_add_cancel, norm_smul, Real.norm_eq_abs] at h
    linarith only [h, h₁, mul_le_mul_of_nonneg_left hv (abs_nonneg t)]
  · have h := norm_sub_le (x-y + t • v₂) (x-y - t • v₁)
    have hid : x-y + t • v₂ - (x-y - t • v₁) = t • (v₁ + v₂) := by
      rw [smul_add]
      abel
    rw [hid, norm_smul, Real.norm_eq_abs] at h
    linarith only [h, h₁, h₂, mul_le_mul_of_nonneg_left hang (abs_nonneg t)]

theorem principal_nonneg {m n : Plane → ℝ} {b d : Symbol} {χ : ℝ → ℝ}
    (hb : ∀ x ξ, 0 ≤ b x ξ) (hd : ∀ x ξ, 0 ≤ d x ξ) (hχ : ∀ t, 0 ≤ χ t)
    (x ζ : Plane) : 0 ≤ principal m n b d χ x ζ := by
  unfold principal
  apply mul_nonneg (by positivity)
  apply integral_nonneg
  intro ξ
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hb _ _) (hd _ _)) (hχ _))
    (hχ _)) (norm_nonneg _)

/-- A single compact set works for every pair of coefficients. The
enlargement is the continuous image of the two compact symbol windows. -/
theorem compact_support {b d : Symbol} {S T : Set (Plane × Plane)}
    (hs : IsCompact S) (ht : IsCompact T)
    (hb : ∀ x ξ, b x ξ ≠ 0 → (x, ξ) ∈ S)
    (hd : ∀ x ξ, d x ξ ≠ 0 → (x, ξ) ∈ T) :
    ∃ K : Set (Plane × Plane), IsCompact K ∧
      ∀ (m n : Plane → ℝ) (χ : ℝ → ℝ) (x ζ : Plane), (x, ζ) ∉ K →
        principal m n b d χ x ζ = 0 := by
  let addMom : (Plane × Plane) × (Plane × Plane) → Plane × Plane :=
    fun z => (z.1.1, z.1.2 + z.2.2)
  have hcont : Continuous addMom := by unfold addMom; fun_prop
  refine ⟨addMom '' (S ×ˢ T), (hs.prod ht).image hcont, ?_⟩
  intro m n χ x ζ hout
  have hz (ξ : Plane) : density m n b d χ x ζ ξ = 0 := by
    by_cases h : b x ξ = 0
    · simp [density, h]
    by_cases k : d x (ζ - ξ) = 0
    · simp [density, k]
    apply False.elim
    apply hout
    exact ⟨((x, ξ), (x, ζ - ξ)), ⟨hb x ξ h, hd x (ζ - ξ) k⟩,
      by simp [addMom, add_comm ξ (ζ - ξ)]⟩
  have he : density m n b d χ x ζ = fun _ => 0 := funext hz
  simp [principal, he]

/-- The spatial derivative is taken *after* the full momentum derivative. -/
def UniformDerivatives (a : ℝ → Symbol) : Prop :=
  ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x ζ : Plane,
    ContDiffAt ℝ ∞ (a h x) ζ ∧
    DifferentiableAt ℝ (fun y => iteratedFDeriv ℝ j (a h y) ζ) x ∧
    ‖iteratedFDeriv ℝ j (a h x) ζ‖ ≤ C ∧
    ‖fderiv ℝ (fun y => iteratedFDeriv ℝ j (a h y) ζ) x‖ ≤ C

def ShortGoal (m n : ℝ → Plane → ℝ) (b d : Symbol) (χ : ℝ → ℝ)
    (TBC TBI : ℝ → Interfaces.Op) (quantizedWithCutoffs : ℝ → Symbol → Interfaces.Op) : Prop :=
  let a := fun h => principal (m h) (n h) b d χ
  (∀ᶠ h in 𝓝[>] (0 : ℝ), RegularLevel (m h) (n h) b d χ) ∧
  UniformDerivatives a ∧
  (∃ K : Set (Plane × Plane), IsCompact K ∧
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x ζ : Plane, (x, ζ) ∉ K → a h x ζ = 0) ∧
  Interfaces.ShortInput TBC TBI (fun h => quantizedWithCutoffs h (a h))

#print axioms angular_identity
#print axioms constraint_gradient
#print axioms angular_separation
#print axioms jac_lower
#print axioms reach_incompatible
#print axioms principal_nonneg
#print axioms compact_support

end Helmholtz.ShortSymbol
end
