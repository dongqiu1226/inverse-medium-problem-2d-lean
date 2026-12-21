import Helmholtz.P1S4Separate

/-! Lemma 4.4, C. Rapid decay of the frozen product, uniformly
over all positive coefficient pairs in a common compact interval. -/
noncomputable section
open Set Filter Topology MeasureTheory Helmholtz.Data
open Helmholtz.P1S4Wave Helmholtz.P1S4Regular
open scoped Real ContDiff
namespace Helmholtz.P1S4Phase

variable {b d : ShortSymbol.Symbol} {χ : ℝ → ℝ} {u D a l R c : ℝ}

theorem bounds (hb : ContDiff ℝ ∞ (Function.uncurry b))
    (hχ : ContDiff ℝ ∞ χ) (hk : HasCompactSupport (Function.uncurry b))
    (hu : 0 < u) (ha : 0 < a) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m ≥ u, ∀ x z t,
      ‖lead b χ m x z t‖ ≤ C ∧
      (far b m a x z t → ‖lead b χ m x z t‖ * size t z ^ j ≤ C) := by
  let K := max (2*π/u) u⁻¹
  obtain ⟨M,hM,h₁⟩ := uniform_integral ha hb hχ hk K 0
  obtain ⟨N,hN,h₂⟩ := uniform_integral ha hb hχ hk K j
  let C := ‖scalar‖ * max M N + 1
  have hcm : ‖scalar‖ * M ≤ C :=
    (mul_le_mul_of_nonneg_left (le_max_left M N) (norm_nonneg _)).trans
      (le_add_of_nonneg_right zero_le_one)
  have hcn : ‖scalar‖ * N ≤ C :=
    (mul_le_mul_of_nonneg_left (le_max_right M N) (norm_nonneg _)).trans
      (le_add_of_nonneg_right zero_le_one)
  refine ⟨C,by unfold C; positivity,?_⟩
  intro m hm x z t
  let p := params m x z t
  have hp : bounded K p := bounded_params hu hm x z t
  let L := size t z
  have hL : 0 < L := size_pos t z
  rw [lead_scale _ _ (hu.trans_le hm),norm_mul]
  constructor
  · exact (mul_le_mul_of_nonneg_left (h₁ p hp L) (norm_nonneg _)).trans hcm
  · intro hsep
    have hv : ∀ ξ, data b χ p ξ ≠ 0 → a ≤ ‖velocity p.1.1 p.1.2 ξ‖^2 := by
      intro ξ hξ
      exact hsep ξ (fun he => hξ (by simp [data,p,params,he]))
    have hi := h₂ p hp L
    rw [← repeated ha hb hχ p (compact_data hk χ p) L hv j,norm_mul,norm_pow,
      Complex.norm_real,Real.norm_of_nonneg hL.le,mul_comm] at hi
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans hcn

theorem rapid_pair (h : Cutoffs b d χ l R c) (hu : 0 < u) (hD : 0 < D) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m ∈ Icc u D, ∀ n ∈ Icc u D, ∀ x z t,
      ‖lead b χ m x z t * lead d χ n x z (-t)‖ ≤ C * (size t z)^(-(j:ℝ)) := by
  obtain ⟨a,ha,hsep⟩ := separates h hu hD
  obtain ⟨M,hM,h₁⟩ := bounds h.bSmooth h.χSmooth h.bCompact hu ha j
  obtain ⟨N,hN,h₂⟩ := bounds h.dSmooth h.χSmooth h.dCompact hu ha j
  refine ⟨M*N*2^j,by positivity,?_⟩
  intro m hm n hn x z t
  have hL := size_pos t z
  have h₃ := h₁ m hm.1 x z t
  have h₄ := h₂ n hn.1 x z (-t)
  rw [size_neg] at h₄
  rw [norm_mul,Real.rpow_neg hL.le,Real.rpow_natCast,← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  by_cases hs : 2 ≤ size t z
  · have hmn : M*N ≤ M*N*2^j :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
    apply le_trans _ hmn
    rcases hsep m hm n hn x z t hs with h₅|h₅
    · rw [mul_right_comm]
      exact mul_le_mul (h₃.2 h₅) h₄.1 (norm_nonneg _) hM.le
    · rw [mul_assoc]
      exact mul_le_mul h₃.1 (h₄.2 h₅) (by positivity) hM.le
  · exact mul_le_mul (mul_le_mul h₃.1 h₄.1 (norm_nonneg _) hM.le)
      (pow_le_pow_left₀ hL.le (le_of_not_ge hs) _) (by positivity) (by positivity)

#print axioms bounds
#print axioms rapid_pair
end Helmholtz.P1S4Phase
end
