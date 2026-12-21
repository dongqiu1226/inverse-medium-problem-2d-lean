import GeWKBCollar

/-!
Lemma 5.2, lines 1526–1527. Classification C.
Quantitative source-patch estimate for the exact Cartesian operator.
The threshold and constant are chosen before scale, observation
point, source and medium.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

variable {H : Cylinder} {r₀ M E P D : ℝ}

theorem source_patch (hH : TwoOrders H) (hr : 0 < r₀)
    (hm : 0 ≤ M) (hp : 0 ≤ P) (hD : 0 ≤ D) (hE : 0 ≤ E) :
    ∃ C K : ℝ, 0 ≤ C ∧ 1 ≤ K ∧
    ∀ k : ℝ, K ≤ k → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → k*ε^2 = 1 →
    ∀ x y : Plane, r₀ ≤ ‖x-y‖ → ∀ φ a b c χ n : ScalarField,
      LocalC φ x → LocalC a x → DifferentiableAt ℝ b x → LocalC c x →
      LocalC χ x → LocalC (freesource H y k) x →
      flatMatch φ a b x y →
      negativeHelmholtz n k (freesource H y k) x = 0 →
      ‖negativeHelmholtz n k (ansatz φ a c k) x‖ ≤ E*ε →
      |χ x| ≤ 1 → |laplace χ x| ≤ D → (∀ i, |dirOne χ x i| ≤ D) →
      (∀ i, |dirOne φ x i| ≤ P) → |c x-b x| ≤ M*ε →
      (∀ i, |dirOne c x i - dirOne b x i| ≤ M/ε) →
      ‖negativeHelmholtz n k (patch χ (ansatz φ a c k) (freesource H y k)) x‖ ≤ C*ε := by
  obtain ⟨N,K,hN,hK,h⟩ := free_collar hH hr
  let A := max N M
  have hA : 0 < A := hN.trans_le (le_max_left _ _)
  refine ⟨patchCost D P A E,K,by unfold patchCost; positivity,hK,?_⟩
  intro k hk ε hε hε₁ hs x y hx φ a b c χ n hφ ha hb hc hχ hv hflat hv₀ hu h₁ h₂ h₃ h₄ h₅ h₆
  have hk₀ := zero_lt_one.trans_le (hK.trans hk)
  have hv₁ := h k hk x y hx φ a b hflat
  have hv₂ : CollarData φ a b (freesource H y k) A k x :=
    ⟨hv₁.1.trans (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),
      fun i ↦ (hv₁.2 i).trans (div_le_div_of_nonneg_right (le_max_left _ _) hk₀.le)⟩
  have hh := patch_size hφ ha.diff hc.diff hb hk₀ hε hε₁ hs hA.le hp hv₂ h₄
    (h₅.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le))
    (fun i ↦ (h₆ i).trans (div_le_div_of_nonneg_right (le_max_right _ _) hε.le))
  exact patch_bound hχ (hφ.wave ha hc k) hv hv₀ hu hA.le hD hε hε₁ h₁ h₂ h₃ hh.1 hh.2

#print axioms source_patch
end Helmholtz.Paper.WKB
end
