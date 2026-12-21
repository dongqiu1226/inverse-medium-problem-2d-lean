import Helmholtz.P1S4Variation
import Helmholtz.P1S4Kernel

/-! Lemma 4.2, C. Transfer rapid operator decay to uniform
pointwise kernel decay under only a polynomial Lipschitz bound.
This also yields the travel test without higher graph norms. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric Helmholtz.Data Helmholtz.Interfaces
open Helmholtz.P1S4Kernel
namespace Helmholtz.P1S4Mean

def LipschitzBudget (W : ℝ → ℝ → Pair → ℂ) (T : ℝ) : Prop :=
  ∃ (k : ℕ) (C : ℝ), 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T →
    ∀ p q, ‖W h t p - W h t q‖ ≤ C*(h^k)⁻¹ * dist p q

def PointRapid (W : ℝ → ℝ → Pair → ℂ) (sep : ℝ → ℝ → Prop) (T : ℝ) : Prop :=
  ∀ N : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
    ∀ t, |t| ≤ T → sep h t → ∀ p, ‖W h t p‖ ≤ D*h^N

theorem rapid {A : ℝ → ℝ → Op} {W : ℝ → ℝ → Pair → ℂ}
    {sep : ℝ → ℝ → Prop} {T : ℝ} (hA : Rapid A sep T)
    (hcont : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T →
      Continuous (W h t) ∧ Represents (A h t) (W h t))
    (hl : LipschitzBudget W T) : PointRapid W sep T := by
  obtain ⟨k,C,hC,h₁⟩ := hl
  intro N
  obtain ⟨D,hD,h₂⟩ := hA (N+(N+k)*2)
  have hu := unit_pos
  refine ⟨C+D/unitArea,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,hcont,h₁,h₂] with h hh hc h₃ h₄ t ht hs p
  have hp : 0 < h := hh
  let r := h^(N+k)
  have hr : 0 < r := by unfold r; positivity
  rw [add_mul]
  refine point (hc t ht).1 (hc t ht).2 hr ?_ ?_
  · intro u hu' v hv'
    have hd : dist (p.1,p.2) (u,v) ≤ r := by
      rw [dist_comm,Prod.dist_eq]
      exact max_le (mem_closedBall.mp hu') (mem_closedBall.mp hv')
    refine (h₃ t ht _ _).trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq ?_)
    unfold r
    rw [pow_add]
    field_simp
  · refine (pair_bound _ _ _ hr).trans
      ((mul_le_mul_of_nonneg_right (h₄ t ht hs) (area_pos hr).le).trans_eq ?_)
    rw [pow_add h N ((N+k)*2),pow_mul,area]
    unfold r
    field_simp

#print axioms rapid
end Helmholtz.P1S4Mean
end
