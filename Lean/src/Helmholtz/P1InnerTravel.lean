import Helmholtz.P1Observation

/-!
Class C. Lemma 5.9, source/main.tex 3192–3231.
Compare the critical coefficients through a fixed finite order and use
both metric-dependent competitor constructions. All exceptional sets
are actual images of the two slope charts.
-/
noncomputable section
namespace Helmholtz.P1ChordArea
open MeasureTheory Set Helmholtz.Data
open scoped ENNReal NNReal
set_option maxHeartbeats 900000

def jetValue (P : ℕ → Pair → ℝ) (J : ℕ) (z : Pair) :=
  ∑ j ∈ Finset.range (J+1), P j z

theorem inner_gap {M C h : ℝ} {J : ℕ} {E : Set Pair}
    {P Q : ℕ → Pair → ℝ} {d e : Pair → ℝ}
    (hJ : M ≤ J+2) (hC : 0 ≤ C) (hh : 0 < h) (h₁ : h ≤ 1)
    (hd : ∀ z ∉ E, |d z - jetValue P J z| ≤ C*h^M)
    (he : ∀ z ∉ E, |e z - jetValue Q J z| ≤ C*h^M)
    (hp : ∀ z ∉ E, ∀ j ≤ J, |P j z - Q j z| ≤ C*h^((J:ℝ)+2)) :
    ∀ z ∉ E, |d z - e z| ≤ ((J:ℝ)+3)*C*h^M := by
  intro z hz
  have hs : |jetValue P J z - jetValue Q J z| ≤ ((J:ℝ)+1)*(C*h^M) := by
    rw [jetValue,jetValue,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ Finset.range (J+1), C*h^M := by
        refine Finset.sum_le_sum fun j hj => (hp z hz j (by simpa using hj)).trans ?_
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh h₁ hJ) hC
      _ = _ := by simp
  obtain ⟨h₂,h₃⟩ := abs_le.mp (hd z hz)
  obtain ⟨h₄,h₅⟩ := abs_le.mp (he z hz)
  obtain ⟨h₆,h₇⟩ := abs_le.mp hs
  exact abs_le.mpr ⟨by linarith only [h₂,h₅,h₆],by linarith only [h₃,h₄,h₇]⟩

theorem two_extensions {M C h : ℝ} {N : ℕ} {L : ℝ≥0} {A B : Charts N L}
    {μ : Measure Pair} (hμ : μ ≤ volume) {F : Set Plane}
    (hF : MeasurableSet F) (hfin : volume F < ⊤)
    {τ σ d e : Pair → ℝ} {J : ℕ} {P Q : ℕ → Pair → ℝ}
    (hJ : M ≤ J+2) (hC : 0 ≤ C) (hh : 0 < h) (h₁ : h ≤ 1)
    (hd : ∀ z ∉ actualBad h (coordinates ⁻¹' F), |d z - jetValue P J z| ≤ C*h^M)
    (he : ∀ z ∉ actualBad h (coordinates ⁻¹' F), |e z - jetValue Q J z| ≤ C*h^M)
    (hp : ∀ z ∉ actualBad h (coordinates ⁻¹' F), ∀ j ≤ J,
      |P j z - Q j z| ≤ C*h^((J:ℝ)+2))
    (hu : Replacement A τ σ d e (C*h^(M+1)))
    (hv : Replacement B σ τ e d (C*h^(M+1))) :
    ∃ U : Set Pair, μ U ≤ ENNReal.ofReal ((N:ℝ)*16*(L:ℝ)^2*volume.real F*h^2) ∧
      ∀ x ∉ U, |τ x - σ x| ≤ ((J:ℝ)+4)*C*h^M := by
  let E := actualBad h (coordinates ⁻¹' F)
  refine ⟨shadow A E ∪ shadow B E,?_,?_⟩
  · refine (measure_union_le _ _).trans ((add_le_add
      (shadow_area hh A hF hfin hμ) (shadow_area hh B hF hfin hμ)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  intro x hx
  have hg := inner_gap hJ hC hh h₁ hd he hp
  have ha : 0 ≤ ((J:ℝ)+3)*C*h^M := by positivity
  have hl := replace_outside ha (fun z hz => (abs_le.mp (hg z hz)).2)
    hu x (fun h => hx (Or.inl h))
  have hr := replace_outside ha (fun z hz => show e z - d z ≤ _ from
    (le_abs_self _).trans (by rw [abs_sub_comm]; exact hg z hz))
    hv x (fun h => hx (Or.inr h))
  have ht := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hh h₁ (show M ≤ M+1 by linarith)) hC
  exact abs_le.mpr ⟨by linarith only [hr,ht], by linarith only [hl,ht]⟩

#print axioms inner_gap
#print axioms two_extensions
end Helmholtz.P1ChordArea
end
