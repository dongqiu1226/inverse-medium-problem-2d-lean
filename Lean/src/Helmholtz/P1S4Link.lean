import Helmholtz.P1S4Fast
import Helmholtz.P1S4Difference

/-! Lemma 4.4, C. Uniform frozen factors with the two physical
right multipliers. Transfer of the exact Fourier representation and
the rapid bounds to the short-time kernel comparison. -/
noncomputable section
open Set Filter Topology MeasureTheory Helmholtz.Data Helmholtz.Interfaces
open Helmholtz.ShortSymbol Helmholtz.P1S4Wave Helmholtz.P1S4Quantize
open Helmholtz.P1S4Regular Helmholtz.P1ShortJoin
namespace Helmholtz.P1S4Representation

variable {m n : ℝ → Plane → ℝ} {b d : Symbol} {χ : ℝ → ℝ} {L : Plane → ℂ}
    {l R c Λ : ℝ}

theorem elliptic (hm : Smoothing m) (hn : Smoothing n) :
    ∃ u D : ℝ, 0 < u ∧ 0 < D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ x, m h x ∈ Icc u D ∧ n h x ∈ Icc u D := by
  obtain ⟨u,M,hp,hM,h₁⟩ := hm.1
  obtain ⟨v,N,hq,_,h₂⟩ := hn.1
  refine ⟨min u v,max M N,lt_min hp hq,hM.trans_le (le_max_left _ _),?_⟩
  filter_upwards [h₁,h₂] with h h₃ h₄ x
  exact ⟨⟨(min_le_left _ _).trans (h₃.2 x).1,(h₃.2 x).2.trans (le_max_left _ _)⟩,
    (min_le_right _ _).trans (h₄.2 x).1,(h₄.2 x).2.trans (le_max_right _ _)⟩

theorem frozen_decay (hm : Smoothing m) (hn : Smoothing n)
    (hw : Cutoffs b d χ l R c) (hp : 0 < Λ) (hL : ∀ y, ‖L y‖ ≤ Λ) :
    rapid (frozen m n b d χ L) := by
  obtain ⟨u,D,hu,hD,h₁⟩ := elliptic hm hn
  intro j
  obtain ⟨C,hC,h₂⟩ := P1S4Phase.rapid_pair hw hu hD j
  refine ⟨C * Λ^2,by positivity,?_⟩
  filter_upwards [h₁] with h h₃ x y t
  let z := h⁻¹ • (x-y)
  let U := lead b χ (m h x) x z t
  let V := lead d χ (n h x) x z (-t)
  change ‖U * L y * (V * L y)‖ ≤ C * Λ^2 * (P1S4Phase.size t z)^(-(j:ℝ))
  rw [show U * L y * (V * L y) = U*V*(L y)^2 by ring,norm_mul,norm_pow,mul_right_comm C]
  have hpos := P1S4Phase.size_pos t z
  exact mul_le_mul (h₂ _ (h₃ x).1 _ (h₃ x).2 x z t)
    (pow_le_pow_left₀ (norm_nonneg _) (hL y) _) (by positivity) (by positivity)

theorem left_bound (hm : Smoothing m) (hw : Cutoffs b d χ l R c)
    (hp : 0 < Λ) (hL : ∀ y, ‖L y‖ ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x y t, ‖left m b χ L h x y t‖ ≤ C := by
  obtain ⟨u,_,hu,_,h₁⟩ := hm.1
  obtain ⟨C,hC,h₂⟩ := P1S4Phase.bounds hw.bSmooth hw.χSmooth hw.bCompact hu zero_lt_one 0
  refine ⟨C*Λ,mul_pos hC hp,?_⟩
  filter_upwards [h₁] with h h₃ x y t
  rw [left,norm_mul]
  exact mul_le_mul (h₂ _ (h₃.2 x).1 x _ t).1 (hL y) (norm_nonneg _) hC.le

theorem comparison (hm : Smoothing m) (hn : Smoothing n)
    (hw : Cutoffs b d χ l R c) (hL : Measurable L) (hp : 0 < Λ) (hΛ : ∀ y, ‖L y‖ ≤ Λ)
    {T Q : ℝ → Op} (hq : ∀ᶠ h in 𝓝[>] (0:ℝ), Quantized (principal (m h) (n h) b d χ) h
      (fun y => L y ^ 2) (Q h)) {S : Term} (hr : rapid S)
    (hs : represented S T) (ht : time_measurable S) :
    represented (fun h x y t => S h x y t - frozen m n b d χ L h x y t)
      (fun h => T h - Q h) :=
  difference hs (frozen_rep hm hn hw hL hq) hr (frozen_decay hm hn hw hp hΛ) ht
    (frozen_measurable hw m n L)

#print axioms elliptic
#print axioms frozen_decay
#print axioms left_bound
#print axioms comparison
end Helmholtz.P1S4Representation
end
