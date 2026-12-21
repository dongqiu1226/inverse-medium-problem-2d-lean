import Helmholtz.P1S6FullSymbol

/-! Lemma 6.3, lines 2513–2555. Class C. Energy localization for every medium in the parameter slab, independent of the geometric inequalities used only for large N. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

open Filter MeasureTheory
open scoped Topology
variable (e : Fin 2 → E) {N : ℝ}

theorem energy_invariant (N t : ℝ) (x : Phase E) : M.p N (M.Φ lee N t x) = M.p N x :=
  M.frozen_energy lee N (par x) t (project x)

theorem carry_zero {a : ℝ → Phase E → ℝ} (h : ∀ y : Phase E, 1 < |M.p N y| → a N y = 0)
    {x : Phase E} (hx : 1 < |M.p N x|) : M.amplitude lee a N x = 0 := by
  have he : ∀ t, a N (M.Φ lee N t x) = 0 :=
    fun t => h _ (by rwa [M.energy_invariant])
  simp [amplitude,carry,timeIntegral,he]

theorem source_energy (hn : 1 ≤ N) (m : ℕ) (x : Phase E) (hx : 1 < |M.p N x|) :
    M.source lee e m N x = 0 := by
  induction m using Nat.strong_induction_on generalizing x with
  | h m ih =>
    cases m with
    | zero =>
      rw [source]
      unfold initialSource shell
      rw [Function.comp_apply,cutoff_zero (by linarith : 1/8 ≤ |M.p N x|),mul_zero]
    | succ n =>
      rw [source]
      apply neg_eq_zero.mpr
      apply Finset.sum_eq_zero
      intro j _
      have he : ∀ᶠ y in 𝓝 x, M.amplitude lee (M.source lee e j.val) N y = 0 := by
        filter_upwards [(M.p_smooth hn).continuous.abs.continuousAt.eventually
          (lt_mem_nhds hx)] with y hy
        exact M.carry_zero lee (ih j.val j.isLt) hy
      unfold D
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero
      intro v _
      exact mul_eq_zero_of_right _ (word_zero he _)

theorem T_energy (hn : 1 ≤ N) (m j : ℕ) (x : Phase E)
    (h : iteratedFDeriv ℝ j (M.T lee e m N) x ≠ 0) : |M.p N x| ≤ 1 := by
  by_contra! hx
  have he : M.T lee e m N =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [(M.p_smooth hn).continuous.abs.continuousAt.eventually
      (lt_mem_nhds hx)] with y hy
    exact mul_eq_zero_of_right _ (M.carry_zero lee (M.source_energy lee e hn m) hy)
  apply h
  rw [(he.iteratedFDeriv (𝕜:=ℝ) j).eq_of_nhds]
  cases j with
  | zero => apply norm_eq_zero.mp;rw [norm_iteratedFDeriv_zero,norm_zero]
  | succ j => rw [iteratedFDeriv_succ_const,Pi.zero_apply]

theorem T_order (m : ℕ) : Weighted (fun x => (W x)⁻¹) (M.T lee e m) := by
  have ht := M.T_bound lee e m
  refine ⟨fun x => (inv_pos.mpr (W_pos x)).le,ht.smooth,fun j => ?_⟩
  obtain ⟨C,L,hC,h⟩ := ht.bound j
  obtain ⟨B,hB,g⟩ := M.compare
  refine ⟨C*B,L,one_le_mul_of_one_le_of_one_le hC hB,fun N hn x hx => ?_⟩
  rw [← div_eq_mul_inv,le_div_iff₀ (W_pos x),mul_right_comm C B]
  have hq := mul_nonneg (zero_le_one.trans hC) (pow_nonneg (zero_le_one.trans hn) L)
  by_cases hz : iteratedFDeriv ℝ j (M.T lee e m N) x = 0
  · rw [hz,norm_zero,zero_mul]
    exact mul_nonneg hq (zero_le_one.trans hB)
  have hv := g N hn x hx
  rw [max_eq_left (M.T_energy lee e hn m j x hz),mul_one] at hv
  exact mul_le_mul (h N hn x hx) hv (W_pos x).le hq

#print axioms energy_invariant
#print axioms carry_zero
#print axioms source_energy
#print axioms T_energy
#print axioms T_order
end Model
end Helmholtz.Instability.P1Flow

