import CnInterpolationEstimate

/-!
Paper lines 706–727. The estimates are uniform for all continuous windows
and all integer cutoffs above an explicit linear threshold. Only the integral
of e over the window is used. The case e=0 almost everywhere is included.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
namespace Helmholtz.Direct.Interpolation


open Helmholtz.Direct.Comparison (penalty)

theorem positive_rate {α D : ℝ} {t : ℕ} (hα : α < 1) (hD : 0 ≤ D) (ht : 1 ≤ t) :
    0 < totalRate α D t :=
  add_pos_of_pos_of_nonneg (nodeRate_pos hα) (mul_nonneg hD (expandRate_pos ht).le)

theorem continuous_band (hd : RootDivision) (hm : DiskMaximum)
    {α C D c : ℝ} (hα₀ : 0 < α) (hα : α < 1) (hD : 0 ≤ D) (hc : 0 < c) :
    ∃ L : ℝ, 0 < L ∧ ∀ K : ℝ, 0 < K → ∀ N : ℕ, graphThreshold C*K ≤ (N:ℝ) →
    ∀ H Y : ℝ, 0 ≤ H → 0 ≤ Y → ∀ e : ℝ → ℝ, (∀ x, 0 ≤ e x) →
    IntegrableOn e (Icc (α*K) K) → ∀ f : ℂ → ℂ, Differentiable ℂ f →
    (∀ z : ℂ, ‖z‖ = (N:ℝ) → ‖f z‖ ≤ H*Real.exp (C*N)*Y) →
    (∀ M : ℕ, 1 ≤ M → 16*K ≤ (M:ℝ) → ∀ k ∈ Icc (α*K) K, ‖f (k:ℂ)‖ ≤ H*
      (Real.exp (D*penalty K M)*e k + Real.exp (-c*(M:ℝ))*Y)) →
    ‖f 0‖ ≤ H*(Real.exp (L*penalty K N)*mean e α K + 2*Real.exp (-(N:ℝ))*Y) := by
  obtain ⟨t,ht,ht'⟩ := choose_cutoff hα hc
  refine ⟨totalRate α D t,positive_rate hα hD ht,?_⟩
  intro K hK N hN H Y hH hY e he hi f hf hh hb
  have hn := threshold_order hK hN
  have hm₀ : N ≤ t*N := le_mul_of_one_le_left (Nat.zero_le _) ht
  have hm₁ : 16*K ≤ ((t*N:ℕ):ℝ) := (threshold_radius hK hN).trans (by exact_mod_cast hm₀)
  exact interpolation_control hd hm hα₀ hα hK hD ht ht' hH hY hN he hi hf hh
    (hb (t*N) (hn.trans hm₀) hm₁)

#print axioms positive_rate
#print axioms continuous_band

end Helmholtz.Direct.Interpolation
end
