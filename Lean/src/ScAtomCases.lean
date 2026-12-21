import ScRetainedRows

/-!
Lemma 4.8, lines 1234–1245. Uniform alternatives for
a localized pair at each time. Use the propagation gain on
either missed leg and the fixed cutoff analysis otherwise.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


def twoCaps (L R D : ℝ) := D + atomCap L R D

variable {a b : Plane → ℂ} {δ L R M H D A h : ℝ}

theorem atom_cap_nn (hl : 0 ≤ L) (hr : 0 ≤ R) (hd : 0 ≤ D) :
    0 ≤ atomCap L R D := mul_nonneg (band_area_nn hr) (mul_nonneg hd (band_area_nn hl))

theorem ordinary_cap {v : Plane → ℂ} (hh : 0 < h) (hu : h ≤ 1)
    (hl : 0 ≤ L) (hr : 0 ≤ R) (hd : 0 ≤ D)
    (hv : rowCap v (D*(h⁻¹)^2)) :
    rowCap v (twoCaps L R D*(h⁻¹)^3) := by
  apply enlarge_row_cap hv
  have h₁ : 1 ≤ h⁻¹ := by simpa [one_div] using one_div_le_one_div_of_le hh hu
  exact mul_le_mul (le_add_of_nonneg_right (atom_cap_nn hl hr hd))
    (pow_le_pow_right₀ h₁ (by decide)) (by positivity)
    (add_nonneg hd (atom_cap_nn hl hr hd))

theorem atom_cases (fw : ForwardCompact) (inv : InverseL1 physicalFrame)
    (ha : ContDiff ℝ ∞ a) (hka : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hkb : HasCompactSupport b)
    (hd : 0 < δ) (hl : 0 ≤ L) (hr : 0 ≤ R)
    (hD : 0 < D) (hH : 0 ≤ H) (hM : 0 < M) (hA : 0 ≤ A) :
    ∃ J : ℝ, 0 < J ∧ ∀ β κ : Plane → ℝ, EnlargedCut R β → EnlargedCut R κ →
      ∀ h, 0 < h → h ≤ 1 → ∀ U V : Plane → ℂ, Atom h L R δ D H a β U →
      Atom h L R δ D H b κ V →
      ∀ r R' : ℝ, (rowCap U (A*h^(M+2)) ∨ rowCap V (A*h^(M+2)) ∨
        ∀ u v, sumSupported h r R' (inserted h β u) (inserted h κ v)) →
      pairAlternatives h r R' (J*h^(M+2)) (twoCaps L R D*(h⁻¹)^3) U V := by
  obtain ⟨J₁,h₁,g₁⟩ := insert_one fw inv ha hka hd hl hr hD hH
    (show 0 < M+2 by positivity)
  obtain ⟨J₂,h₂,g₂⟩ := insert_one fw inv hb hkb hd hl hr hD hH
    (show 0 < M+2 by positivity)
  have h₃ := band_area_nn hl
  let J := J₁+J₂+A*bandArea L
  have hj : 0 < J := by unfold J; positivity
  refine ⟨J,hj,?_⟩
  intro β κ hβ hκ h' hh hu U V hU hV r R' h
  have he {u : Plane → ℂ} (hc : rowCap u (A*h'^(M+2)))
      (hs : ∀ x, L < ‖x‖ → u x = 0) : rowSize u (J*h'^(M+2)) := by
    have hw := controlled_support hl (by positivity) hc hs
    rw [mul_right_comm A] at hw
    exact enlarge_row_size hw (by positivity) (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (add_pos h₁ h₂).le) (by positivity))
  have hv := ordinary_cap hh hu hl hr hD.le hV.size
  rcases h with h | h | h
  · exact Or.inl ⟨he h hU.compact,hv⟩
  · exact Or.inr (Or.inl ⟨ordinary_cap hh hu hl hr hD.le hU.size,he h hV.compact⟩)
  obtain ⟨u,hi,hm,hc,he₁⟩ := g₁ _ hβ h' hh _ hU
  obtain ⟨v,hj,_,_,he₂⟩ := g₂ _ hκ h' hh _ hV
  have hs : 0 ≤ A*bandArea L := mul_nonneg hA h₃
  refine Or.inr (Or.inr ⟨_,_,hi,hj,h u v,hm,
    enlarge_row_size he₁ (by positivity) ?_,enlarge_row_size he₂ (by positivity) ?_,
    hv,enlarge_row_cap hc ?_⟩)
  · exact mul_le_mul_of_nonneg_right (show J₁ ≤ J by unfold J; linarith) (by positivity)
  · exact mul_le_mul_of_nonneg_right (show J₂ ≤ J by unfold J; linarith) (by positivity)
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD.le) (by positivity)

#print axioms atom_cap_nn
#print axioms ordinary_cap
#print axioms atom_cases

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
