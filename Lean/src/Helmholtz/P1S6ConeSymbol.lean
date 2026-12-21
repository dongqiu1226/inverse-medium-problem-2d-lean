import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Helmholtz.P1S6AxisStrip

/-! Lemma 6.2, lines 2327–2335. Class C. Smooth nonvacuous compact directional cutoffs on the physical phase space with the two distinct cone margins. -/
noncomputable section
open Set
open scoped ContDiff
namespace Helmholtz.Instability.P1Flow.Model

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Model E) {σ δ : ℝ} {e : E}

theorem cone_symbol (bg : M.Background) (hσ : |σ| = 1) (he : ‖e‖ = 1) (hδ : 0 < δ) :
    ∃ p : E × E → ℝ, ContDiff ℝ ∞ p ∧ HasCompactSupport p ∧
      (∀ x ∈ tsupport p, 1 - 2*δ ≤ σ * inner ℝ e x.2) ∧
      ∀ x : E × E, ‖x.1‖ ≤ 1/2 → M.Char x → 1 - δ ≤ σ * inner ℝ e x.2 → p x = 1 := by
  let f : ContDiffBump (0:E) := ⟨3/4,1,by norm_num,by norm_num⟩
  let g : ContDiffBump (0:E) := ⟨3/2,2,by norm_num,by norm_num⟩
  let b : ContDiffBump (0:ℝ) := ⟨(3/2)*δ,2*δ,by positivity,by linarith⟩
  let z := fun x : E × E => σ * inner ℝ e x.2 - 1
  let p := fun x : E × E => f x.1 * g x.2 * b (z x)
  have hz : ContDiff ℝ ∞ z := (contDiff_const.mul
      (contDiff_const.inner ℝ contDiff_snd)).sub contDiff_const
  have hp : ContDiff ℝ ∞ p := ((f.contDiff.comp contDiff_fst).mul
    (g.contDiff.comp contDiff_snd)).mul (b.contDiff.comp hz)
  refine ⟨p,hp,?_,?_,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0:E) 1).prod (isCompact_closedBall (0:E) 2))
    intro x hx
    obtain ⟨hh,_⟩ := mul_ne_zero_iff.mp (show f x.1 * g x.2 * b (z x) ≠ 0 from hx)
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hh
    change dist x.1 0 ≤ 1 ∧ dist x.2 0 ≤ 2
    exact ⟨le_of_not_gt fun h => h₁ (f.zero_of_le_dist h.le),
      le_of_not_gt fun h => h₂ (g.zero_of_le_dist h.le)⟩
  · have hc : IsClosed {x | -(2*δ) ≤ z x} := isClosed_le continuous_const hz.continuous
    have hs : tsupport p ⊆ {x | -(2*δ) ≤ z x} := by
      apply closure_minimal _ hc
      intro x hx
      have h₁ : b (z x) ≠ 0 := (mul_ne_zero_iff.mp (show f x.1 * g x.2 * b (z x) ≠ 0 from hx)).2
      have h₂ : |z x| < 2*δ := lt_of_not_ge fun h => h₁ (b.zero_of_le_dist (by
        rw [dist_zero_right,Real.norm_eq_abs];exact h))
      exact (abs_lt.mp h₂).1.le
    intro x hx
    have hh : -(2*δ) ≤ σ * inner ℝ e x.2 - 1 := hs hx
    linarith
  intro x hx hchar hc
  have h₁ : ‖x.2‖ ≤ 1 := by
    unfold Char at hchar
    nlinarith [(bg.range x.1).2]
  have h₂ : σ * inner ℝ e x.2 ≤ 1 := by
    apply (le_abs_self _).trans
    rw [abs_mul,hσ,one_mul]
    have hh := abs_real_inner_le_norm e x.2
    rw [he,one_mul] at hh
    exact hh.trans h₁
  have hb : |z x| ≤ (3/2)*δ := by unfold z;apply abs_le.mpr;constructor <;> linarith
  unfold p
  rw [f.one_of_mem_closedBall (by rw [Metric.mem_closedBall,dist_zero_right];change _ ≤ 3/4;linarith),
    g.one_of_mem_closedBall (by rw [Metric.mem_closedBall,dist_zero_right];change _ ≤ 3/2;linarith),
    b.one_of_mem_closedBall (by rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs];exact hb),
    one_mul,one_mul]

#print axioms cone_symbol
end Helmholtz.Instability.P1Flow.Model

