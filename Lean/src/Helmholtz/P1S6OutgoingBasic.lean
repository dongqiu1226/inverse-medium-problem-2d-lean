import Helmholtz.P1S6Small

/-! Lemma 6.2, lines 2310–2332. Class C. The rapid estimates survive composition with fields of polynomial growth along any admissible positive sequence. -/
noncomputable section
open Set Topology ContinuousLinearMap
open scoped ContDiff
namespace Helmholtz.Instability.P1HS

open P1Flow P1Flow.Cutoff Filter
open scoped Real
namespace Cone

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {t : ℕ → ℝ} {u v : ℕ → X} {R : ℕ → X →L[ℂ] X}

def Moderate (t : ℕ → ℝ) (u : ℕ → X) :=
  ∃ l : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ‖u i‖ ≤ C*(t i^l)⁻¹

def Negligible (t : ℕ → ℝ) (u : ℕ → X) := ∀ r : ℕ, Small t r u

omit [NormedSpace ℂ X] in
theorem Negligible.add (hu : Negligible t u) (hv : Negligible t v) :
    Negligible t (fun i => u i + v i) := fun r => (hu r).add (hv r)

theorem negligible_apply (ht : ∀ i, 0 < t i) (hr : ∀ r, Small t r R)
    (hu : Moderate t u) : Negligible t (fun i => R i (u i)) := by
  obtain ⟨l,C,hC,h⟩ := hu
  intro r
  obtain ⟨D,hD⟩ := hr (r+l)
  refine ⟨D*C,?_⟩
  filter_upwards [h,hD] with i hi hj
  have hp := ht i
  refine ((R i).le_opNorm _).trans ((mul_le_mul hj hi (norm_nonneg _)
    ((norm_nonneg _).trans hj)).trans_eq ?_)
  rw [pow_add]
  field_simp

theorem Moderate.act (ht : ∀ i, 0 < t i) (hu : Moderate t u)
    {d : ℕ} {D : ℝ} (hd : 0 ≤ D) (hr : ∀ i, ‖R i‖ ≤ D*(t i^d)⁻¹) :
    Moderate t (fun i => R i (u i)) := by
  obtain ⟨l,C,hC,h⟩ := hu
  refine ⟨d+l,D*C,mul_nonneg hd hC,?_⟩
  filter_upwards [h] with i hi
  have hp := ht i
  refine ((R i).le_opNorm _).trans ((mul_le_mul (hr i) hi (norm_nonneg _)
    (by positivity)).trans_eq ?_)
  rw [pow_add]
  field_simp

#print axioms Negligible.add
#print axioms negligible_apply
#print axioms Moderate.act
end Cone
end Helmholtz.Instability.P1HS

