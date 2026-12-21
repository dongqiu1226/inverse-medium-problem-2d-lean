import Helmholtz.P1S6FieldSolution
import Helmholtz.P1S6Lifted

/-! Lemma 6.3, lines 2513–2555. Class C. Recover the physical parameter and physical velocity from the augmented equation. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {J : (E →L[ℝ] ℝ) →L[ℝ] E} {q r : E → ℝ}
    {N C : ℝ} {L n : ℕ} {x : Phase E}

theorem par_field (J : (E →L[ℝ] ℝ) →L[ℝ] E) (r q : E → ℝ) (x : Phase E) :
    par (field J r q 1 x) = 0 := by
  change ((0:ℝ) + 0 + par x * (((1:ℝ)^3)⁻¹ * 0)) = 0
  ring

theorem par_preserved {Φ : ℝ → Phase E → Phase E} (init : ∀ x, Φ 0 x = x)
    (ode : ∀ t y, HasDerivAt (fun s => Φ s y) (field J r q 1 (Φ t y)) t)
    (t : ℝ) (x : Phase E) : par (Φ t x) = par x := by
  have h (u : ℝ) : HasDerivAt (fun s => par (Φ s x)) 0 u := by
    have hh := (par (E:=E)).hasFDerivAt.comp_hasDerivAt u (ode u x)
    rw [par_field] at hh
    exact hh
  have he := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt)
    (fun s => (h s).deriv) t 0
  simpa only [init] using he

theorem project_field (J : (E →L[ℝ] ℝ) →L[ℝ] E) (r q : E → ℝ) (x : Phase E) :
    project (field J r q 1 x) = velocity J r q (par x) (project x) := by
  change ((2:ℝ) • x.2.1 + 0 + par x • (((1:ℝ)^3)⁻¹ • (0:E)),
    (0:E) + J (fderiv ℝ r x.1) + par x • (((1:ℝ)^3)⁻¹ • J (fderiv ℝ q x.1))) =
    ((2:ℝ) • x.2.1,J (fderiv ℝ r x.1) + par x • J (fderiv ℝ q x.1))
  simp

theorem physical_solution [FiniteDimensional ℝ E] (lee : LeeFlow (Phase E)) (hj : ‖J‖ ≤ 1)
    (hr : ContDiff ℝ ∞ r) (hrc : HasCompactSupport r)
    (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) :
    ∃ φ : ℝ → Phase E → E × E, ContDiff ℝ ∞ (Function.uncurry φ) ∧
      (∀ x, φ 0 x = project x) ∧
      ∀ t x, HasDerivAt (fun s => φ s x) (velocity J r q (par x) (φ t x)) t := by
  obtain ⟨Φ,hΦ,hi,ho⟩ := field_solution lee hj hr hrc hq hc
  refine ⟨fun t x => project (Φ t x),(project (E:=E)).contDiff.comp hΦ,
    fun x => congrArg project (hi x),fun t x => ?_⟩
  have h := (project (E:=E)).hasFDerivAt.comp_hasDerivAt t (ho t x)
  rw [project_field,par_preserved hi ho] at h
  exact h

#print axioms par_field
#print axioms par_preserved
#print axioms project_field
#print axioms physical_solution
end Helmholtz.Instability.P1Flow

