import WFB3NormBridge
import Helmholtz.SimplePaper

/- Theorem 1.2. Enlarge the upper constant once for the whole physical ball.
No smallness of ε relative to the frequency or mismatch cutoffs is used. -/
noncomputable section
namespace Helmholtz.Simple
open Helmholtz.Data Helmholtz.P1S5Flow MeasureTheory

structure AnalyticBounds (S : Set Medium) (F : Forward) (m : ℝ) (p : Parameters m) : Prop where
  continuous : ∀ a ∈ S, ContinuousOn (F a) (Set.Ici 1)
  geometric : ∀ a ∈ S, ∀ b ∈ S, ∀ K : ℝ, p.K₀ < K → ∀ k ∈ Data.band K,
    mismatch F a b k < p.t₀ →
    ∃ H : ℝ, 0 ≤ H ∧
      (k⁻¹ ≤ mismatch F a b k →
        CoarseInput m k⁻¹ (mismatch F a b k) H (energyError a b) (uniformError a b) p.C) ∧
      (mismatch F a b k < k⁻¹ →
        FineInput m k⁻¹ (mismatch F a b k) H (energyError a b) (uniformError a b) p.C p.b p.c p.B)
  continued : ∀ a ∈ S, ∀ b ∈ S, ∀ K δ : ℝ, 2 ≤ K → 0 < δ → onMean F K δ a b →
    let Q := effectiveRadius K δ
    p.D * K ≤ Q → ∃ l z : ℝ, 0 ≤ l ∧ 0 ≤ z ∧
      l + z / Q ≤ p.A * Real.exp (-(p.a * Q)) ∧
      energyError a b ≤ l + p.A * Q ^ (-m) ∧
      uniformError a b ≤ z + p.A * Q ^ (-m)

theorem physical_input {l : ℕ} {β ε m : ℝ} {F : Forward} {p : Parameters m}
    (h : AnalyticBounds (smallClass l β ε) F m p) :
    ∃ q : Parameters m, p.A ≤ q.A ∧ q.K₀ = p.K₀ ∧ q.t₀ = p.t₀ ∧
      PaperInput (smallClass l β ε) F m q := by
  have hk : 0 < p.K₀ := by linarith [p.hK₀]
  have ht := p.ht₀
  let r := min (p.t₀ ^ (m + 1 / 2)) (p.K₀ ^ (-m))
  let s := min (p.t₀ ^ m) (p.K₀ ^ (-m))
  have hr : 0 < r := by unfold r; positivity
  have hs : 0 < s := by unfold s; positivity
  let A := max p.A (max (supportCost * (2*ε) / r) (2*ε / s))
  have hA : p.A ≤ A := le_max_left _ _
  let q : Parameters m :=
    { p with
      A := A
      hA := p.hA.trans_le hA
      dominates := p.dominates.trans hA }
  refine ⟨q,hA,rfl,rfl,?_,?_,?_,h.geometric,?_⟩
  · intro a ha b hb
    exact (small_energy_bound ha hb).trans ((div_le_iff₀ hr).mp
      ((le_max_left _ _).trans (le_max_right _ _)))
  · intro a ha b hb
    exact (small_uniform_bound ha hb).trans ((div_le_iff₀ hs).mp
      ((le_max_right _ _).trans (le_max_right _ _)))
  · intro a ha b hb K hK
    exact ((h.continuous a ha).sub (h.continuous b hb)).norm.mono
      (fun k hk => show 1 ≤ k from by linarith [show K/2 ≤ k from hk.1])
  · intro a ha b hb K δ hK hδ hmean
    dsimp only
    intro hQ
    obtain ⟨x,z,hx,hz,hex,h₂,hu⟩ := h.continued a ha b hb K δ hK hδ hmean hQ
    have hpos : 0 < effectiveRadius K δ :=
      lt_of_lt_of_le (mul_pos (zero_lt_one.trans_le p.hD) (by linarith)) hQ
    have htail := mul_le_mul_of_nonneg_right hA
      (Real.rpow_pos_of_pos hpos (-m)).le
    exact ⟨x,z,hx,hz,hex.trans (mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le),
      h₂.trans (add_le_add le_rfl htail),hu.trans (add_le_add le_rfl htail)⟩

#print axioms physical_input
end Helmholtz.Simple
end
