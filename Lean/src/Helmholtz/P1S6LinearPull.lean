import Helmholtz.P1S6Leading

/-! Lemma 6.3, lines 2513–2555. Class C. Pullback bounds for linear changes of variables and uniform cutoff estimates. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

universe u
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem pull {f : F → G} (hf : ContDiff ℝ ∞ f)
    (L : E →L[ℝ] F) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x)‖ * ‖L‖^n := by
  rw [L.iteratedFDeriv_comp_right (contDiff_infty.mp hf n) x le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq ?_
  simp

theorem contract {f : F → G} (hf : ContDiff ℝ ∞ f)
    (L : E →L[ℝ] F) (hl : ‖L‖ ≤ 1) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x)‖ :=
  (pull hf L n x).trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hl))

theorem linear_diff (L : E →L[ℝ] F) (i : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ (i+1) L x‖ ≤ ‖L‖ := by
  rw [← norm_iteratedFDeriv_fderiv]
  have he : fderiv ℝ L = fun _ => L := funext fun _ => L.hasFDerivAt.fderiv
  rw [he]
  cases i with
  | zero => rw [norm_iteratedFDeriv_zero]
  | succ i =>
    rw [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]
    exact norm_nonneg _

theorem compact_diff {f : E → F} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ C := by
  have hb (i : ℕ) : ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ C :=
    (hc.iteratedFDeriv i).exists_bound_of_continuous
      ((contDiff_infty.mp hf i).continuous_iteratedFDeriv le_rfl)
  choose c h using hb
  obtain ⟨C,hC⟩ := ((Finset.range (n+1)).finite_toSet.image c).bddAbove
  refine ⟨max 1 C,le_max_left _ _,fun i hi x => (h i x).trans ?_⟩
  exact (hC (show c i ∈ c '' (Finset.range (n+1) : Set ℕ) from
    ⟨i,Finset.mem_range.mpr (by omega),rfl⟩)).trans (le_max_right _ _)

#print axioms pull
#print axioms contract
#print axioms linear_diff
#print axioms compact_diff
end Helmholtz.Instability.P1Flow

