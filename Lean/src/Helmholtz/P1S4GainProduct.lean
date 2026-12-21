import Helmholtz.P1S4Avoid
import Helmholtz.P1S4Clamp
import Helmholtz.P1S4Normalize

/-! Lemma 4.4, C. A single common cutoff works for every
decay order, for arbitrary right factors obeying the one-leg
propagation estimate. The sign of the second time is reversed. -/
noncomputable section
open Set Filter Topology MeasureTheory
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1ShortJoin Helmholtz.P1S4Short Helmholtz.P1S4Regular
open scoped Real
namespace Helmholtz.P1S4Actual

variable {m n : ℝ → Plane → ℝ} {b d : Symbol} {χ : ℝ → ℝ} {l R c : ℝ}

def reverseTime (K : Term) : Term := fun h x y t => K h x y (-t)

theorem gain_product (hm : Smoothing m) (hn : Smoothing n) (hw : Cutoffs b d χ l R c) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ U V : Term, Clamp U → bounded U → bounded V →
    Gain m b U → Gain n d V → ∀ ω : ℝ → ℂ, Continuous ω → HasCompactSupport ω →
    (∀ s, ω s ≠ 0 → |s| ≤ τ) → rapid (cut ω U (reverseTime V)) := by
  obtain ⟨T,ε,hT,he,ha⟩ := avoid hm hn hw
  refine ⟨T/(2*π),by positivity,?_⟩
  intro U V hu hU hV h₁ h₂ ω hω hk hs N
  obtain ⟨D,hD,hd⟩ := hu
  obtain ⟨A,hA,hu⟩ := hU
  obtain ⟨B,hB,hv⟩ := hV
  obtain ⟨P,hP,hp⟩ := h₁ (T+D) (by positivity) ε he N
  obtain ⟨Q,hQ,hq⟩ := h₂ (T+D) (by positivity) ε he N
  obtain ⟨W,hW,hΩ⟩ := bounded_cutoff hk hω
  refine ⟨W*max (P*B) (Q*A),by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,ha,hd,hu,hv,hp,hq] with h hh h₃ h₄ h₅ h₆ h₇ h₈ x y t
  apply restore hh
  by_cases ho : ω (h*t) = 0
  · rw [cut,ho,zero_mul,norm_zero,mul_zero]
    positivity
  by_cases hz : U h x y t = 0
  · rw [cut,hz,zero_mul,mul_zero,norm_zero,mul_zero]
    positivity
  have ht : |h*tau t| ≤ T := by
    rw [show h*tau t = h*t*(2*π) by unfold tau; ring,abs_mul,abs_of_pos
      (by positivity : 0 < 2*π)]
    exact (le_div_iff₀ (by positivity : 0 < 2*π)).mp (hs _ ho)
  have hL : distance x y (h*tau t) ≤ T+D := add_le_add ht (h₄ _ _ _ hz)
  have H : Miss (m h) b ε x y (h*tau t) ∨ Miss (n h) d ε x y (-(h*tau t)) := by
    rcases lt_or_ge 0 (distance x y (h*tau t)) with hl|hl
    · exact h₃ _ _ _ ht hl
    left
    intro ξ hξ w htraj
    exact (mul_nonpos_of_nonneg_of_nonpos he.le hl).trans (norm_nonneg _)
  have hp' := weight_pos hh x y (h*tau t)
  rw [cut,reverseTime,norm_mul,norm_mul,mul_left_comm]
  apply mul_le_mul (hΩ (h*t)) _ (by positivity) hW.le
  rcases H with hm'|hn'
  · rw [← mul_assoc]
    exact (mul_le_mul (h₇ _ _ _ hL hm') (h₆ _ _ _) (norm_nonneg _) hP.le).trans (le_max_left _ _)
  have hL' : distance x y (h*tau (-t)) ≤ T+D := by
    simpa only [tau_neg,mul_neg,distance,abs_neg] using hL
  have h₉ := h₈ x y (-t) hL' (by rwa [tau_neg,mul_neg])
  rw [tau_neg,mul_neg,weight_neg] at h₉
  rw [mul_comm ‖U h x y t‖,← mul_assoc]
  exact (mul_le_mul h₉ (h₅ _ _ _) (norm_nonneg _) hQ.le).trans (le_max_right _ _)

#print axioms gain_product
end Helmholtz.P1S4Actual
end
