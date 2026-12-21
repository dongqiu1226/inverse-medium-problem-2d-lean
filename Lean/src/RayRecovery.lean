import RayDomination

/-!
Lemmas 5.5 and 5.7. One coercivity constant is chosen before the medium,
the kernel, any scale, and the L² source. The pointwise asymptotics
needed to instantiate H remain open. No restriction to discrete scales.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open MeasureTheory Set Metric Filter
open scoped Real

theorem transfer_bound {C a η L F Y : ℝ}
    (ha : 0 ≤ a) (hl : 0 ≤ L) (hc : L ≤ C*Y)
    (he : |F - a * Y^2| ≤ η) :
    a * L^2 ≤ C^2 * (F + η) := by
  have h₁ : L^2 ≤ (C*Y)^2 := pow_le_pow_left₀ hl hc 2
  have h₂ : a * Y^2 ≤ F + η := by linarith [(abs_le.mp he).1]
  calc
    a * L^2 ≤ a * (C*Y)^2 := mul_le_mul_of_nonneg_left h₁ ha
    _ = C^2 * (a * Y^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)

theorem uniform_recovery {S : Set Medium} (_hne : S.Nonempty)
    {b : ℝ} {u : Rays} {τ : ExitTimes} {J : Medium → Contrast → InData b}
    (hin : RayInput S b u τ J) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n ∈ S, ∀ (Q : Entry) (P : Center), PullbackNull b Q →
      Through n τ Q P → Santalo n b u τ Q →
      ∀ j : Kernel, PolarLaw n u τ Q P j →
      Measurable (Function.uncurry j) →
      (∀ x ∈ D, ∀ y ∈ D, x ≠ y → j x y = j y x) →
      ∀ M T : ℝ, 0 ≤ M → (∀ y ∈ D, (n.n y)⁻¹ ≤ M) →
      (∀ᵐ x ∂area, ∀ᵐ θ ∂circle, τ n (Q x θ) ≤ T) →
      ∀ H : Kernel, Measurable (Function.uncurry H) →
      ∀ A a ε : ℝ, 0 ≤ A → 0 ≤ a → 0 ≤ ε →
      OffDiag H (normal j) A → OffDiag (defect H (normal j) a) (normal j) ε →
      ∀ v : Contrast, Supported v →
        a * (negativeHalf v)^2 ≤ C * (form H v + ε * rowConstant M T * ‖v‖^2) := by
  obtain ⟨_,_,hrep,B,hb,hbnd⟩ := hin
  refine ⟨B^2,by positivity,?_⟩
  intro n hn Q P hq hp hs j hl hj hsym M T hm hnm ht H hh A a ε hA ha he hsize herr v hv
  have hneg : 0 ≤ negativeHalf v := by rw [← half_norm]; exact norm_nonneg _
  exact transfer_bound ha hneg (hbnd n hn v hv)
    (geometric_error hn hrep hq hp hs hl hj hsym hm hnm ht hh hA he hsize herr hv)

/-- The row version does not assume a small pointwise factor at the
diagonal. It permits a concentrated error with large amplitude. -/
theorem uniform_from_rows {S : Set Medium} (_hne : S.Nonempty)
    {b : ℝ} {u : Rays} {τ : ExitTimes} {J : Medium → Contrast → InData b}
    (hin : RayInput S b u τ J) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n ∈ S, ∀ (Q : Entry) (P : Center), PullbackNull b Q →
      Through n τ Q P → Santalo n b u τ Q →
      ∀ j : Kernel, PolarLaw n u τ Q P j →
      Measurable (Function.uncurry j) →
      ∀ L : ℝ, Schur (normal j) L →
      ∀ H : Kernel, ∀ a ε : ℝ, 0 ≤ a → Schur (defect H (normal j) a) ε →
      ∀ v : Contrast, Supported v → Integrable (score H v) square →
        a * (negativeHalf v)^2 ≤ C * (form H v + ε * ‖v‖^2) := by
  obtain ⟨_,_,hrep,B,hb,hbnd⟩ := hin
  refine ⟨B^2,by positivity,?_⟩
  intro n hn Q P hq hp hs j hl hj L hk H a ε ha he v hv hi
  have hneg : 0 ≤ negativeHalf v := by rw [← half_norm]; exact norm_nonneg _
  refine transfer_bound ha hneg (hbnd n hn v hv) ?_
  have hp' := geometric_pair hn hrep hq hp hs hl hj hk hv hv
  rw [real_inner_self_eq_norm_sq] at hp'
  rw [hp']
  refine form_comparison hk he v hi ?_
  filter_upwards with p
  unfold defect
  ring

#print axioms transfer_bound
#print axioms uniform_recovery
#print axioms uniform_from_rows
end Helmholtz.Interfaces.RayForms
end
