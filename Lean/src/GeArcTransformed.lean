import GeArcCollect

/-!
Lemma 5.6, lines 1749–1757 and 1787–1845. Classification C.
Complete estimate in Morse coordinates. The reduction on the actual
boundary still needs the Morse chart, its parameter dependence, the
Jacobi normalization and the nonstationary bound.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

variable {b M E R r : ℝ}

theorem transformed_estimate (hF : FresnelLimit) (hb : 0 < b)
    (hm : 0 ≤ M) (hE : 0 ≤ E) (hR : 1 ≤ R) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ κ k : ℝ, 1 ≤ |κ| → 1 ≤ k → ∀ ρ ∈ Ioc (0:ℝ) R,
      ∀ s : ℝ, s = ρ*Real.sqrt |κ| → ∀ p : Amp b,
      (1 ≤ s ∨ r ≤ ρ → Strong p M ρ) →
      (s < 1 → ρ < r → ∃ q : Amp b, Strong q M 1 ∧ Weak (p.sub q) M ρ) →
      ∀ f g : ℝ → ℂ, FirstC f g b →
      (∀ x ∈ sym b, ‖f x‖ ≤ M ∧ ‖g x‖ ≤ M) →
      ∀ u e : ℂ, ‖u‖ = 1 → ‖e‖ ≤ E*(1/|κ|^2 + 1/(k*|κ|)) →
      |‖measured κ k p f u e‖^2 - (2*Real.pi/|κ|)*(p.f 0)^2| ≤
        C*budget |κ| s k := by
  obtain ⟨A,ha,h⟩ := real_uniform hF hb hm hR hr
  have hd := fieldPrice_pos hb hm ha hE
  refine ⟨squarePrice (fieldPrice b M A E) M,squarePrice_pos hd hm,?_⟩
  intro κ k hk hK ρ hρ s he p hp hq f g hf hc u e hu h₁
  have ht := zero_lt_one.trans_le hk
  have hρ₀ := hρ.1
  have hs : 0 < s := by rw [he]; positivity
  obtain ⟨v,hv,hp₀,hp'⟩ := h κ hk ρ hρ s he p hp hq
  exact rotation_transfer hu hk hs hK hd.le hp₀ hv
    (physical_error hk hs hK hb hm ha hE hf hc hu h₁ hp')

theorem nonstationary_estimate (hE : 0 ≤ E) {κ k s : ℝ}
    (hk : 1 ≤ |κ|) (hs : 0 < s) (hK : 1 ≤ k)
    {e : ℂ} (he : ‖e‖ ≤ E*(1/|κ|^2 + 1/(k*|κ|))) :
    ‖e‖^2 ≤ (3*E^2)*budget |κ| s k := by
  have hl := zero_lt_one.trans_le hk
  obtain ⟨h₁,h₂,_,_,_⟩ := reduced_bounds hk hs hK
  have h₃ := he.trans (mul_le_mul_of_nonneg_left (nonstat_budget hk hs hK) hE)
  have hh : reduced |κ| s k ^2 ≤ 3*reduced |κ| s k := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right h₂ h₁.le
  rw [budget_eq hl]
  refine (pow_le_pow_left₀ (norm_nonneg _) h₃ 2).trans ?_
  rw [mul_pow,mul_pow]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hh (sq_nonneg _)) (sq_nonneg _)).trans_eq (by ring)

#print axioms transformed_estimate
#print axioms nonstationary_estimate
end Helmholtz.Simple.FiniteMorse.RealArc
end
