import Helmholtz.P1ChordArea
import Helmholtz.Data

/-!
Class C. Lemma 5.9, source/main.tex 3171–3185 and 3221–3231.
Transfer the exceptional set through finitely many angular charts. The
number of charts and Lipschitz norm determine the constant. No uniform
lower bound on the distance from the exceptional set is used.
-/
noncomputable section
namespace Helmholtz.P1ChordArea
open MeasureTheory Set Real Helmholtz.Data
open scoped ENNReal NNReal
set_option maxHeartbeats 800000

def actualBad (h : ℝ) (F : Set Pair) : Set Pair :=
  {z | z.1 ∈ Icc (-(π/2)) (3*π/2) ∧ |z.2| ≤ 1/5 ∧
    (cos z.1 = 0 ∨ (tan z.1/h,z.2/(h*cos z.1)) ∈ F)}

theorem actual_subset (h : ℝ) (F : Set Pair) : actualBad h F ⊆ excluded h F := by
  rintro ⟨θ,p⟩ ⟨⟨hl,hu⟩,hp,hb⟩
  dsimp only at hl hu hp hb
  by_cases hv : θ ∈ ({-(π/2),π/2,3*π/2} : Set ℝ)
  · exact Or.inr ⟨hv,mem_univ _⟩
  left
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
  rcases lt_or_gt_of_ne hv.2.1 with hd|hd
  · left
    have hl' := lt_of_le_of_ne hl (Ne.symm hv.1)
    exact ⟨hl',hd,hp,hb.resolve_left (cos_pos_of_mem_Ioo ⟨hl',hd⟩).ne'⟩
  · right
    have h₁ : -(π/2) < θ-π := by linarith
    have h₂ : θ-π < π/2 := by linarith [lt_of_le_of_ne hu hv.2.2]
    have hcos : cos (θ-π) = -cos θ := by simp [cos_sub]
    have hne : cos θ ≠ 0 := by
      have hc : 0 < cos (θ-π) := cos_pos_of_mem_Ioo ⟨h₁,h₂⟩
      linarith
    refine ⟨(θ-π,-p),⟨h₁,h₂,by simpa using hp,?_⟩,by simp [reverseLine]⟩
    dsimp only
    rw [Real.tan_sub_pi,hcos,mul_neg,neg_div_neg_eq]
    exact hb.resolve_left hne

/-- A finite collection of local parametrizations of the extended rays.
Arc length coordinates on the observation circle may be split at the seam. -/
structure Charts (N : ℕ) (L : ℝ≥0) where
  domain : Fin N → Set Pair
  extend : Fin N → Pair → Pair
  lip : ∀ i, LipschitzOnWith L (extend i) (domain i)

def shadow {N : ℕ} {L : ℝ≥0} (A : Charts N L) (E : Set Pair) :=
  ⋃ i, A.extend i '' (A.domain i ∩ E)

theorem shadow_area {h : ℝ} (hh : 0 < h) {N : ℕ} {L : ℝ≥0}
    (A : Charts N L) {F : Set Plane} (hF : MeasurableSet F)
    (hfin : volume F < ⊤) {μ : Measure Pair} (hμ : μ ≤ volume) :
    μ (shadow A (actualBad h (coordinates ⁻¹' F))) ≤
      ENNReal.ofReal ((N:ℝ) * 8*(L:ℝ)^2*volume.real F*h^2) := by
  unfold shadow
  let B := ENNReal.ofReal (8*(L:ℝ)^2*h^2) * volume F
  have he (i : Fin N) :
      μ (A.extend i '' (A.domain i ∩ actualBad h (coordinates ⁻¹' F))) ≤ B := by
    refine (hμ _).trans ((measure_mono (image_mono
      (inter_subset_inter_right _ (actual_subset h (coordinates ⁻¹' F))))).trans ?_)
    exact extended_area hh hF (A.lip i)
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum he).trans ?_)
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold B
  rw [← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_mul (by positivity)]
  rw [show (N:ℝ≥0∞) = ENNReal.ofReal (N:ℝ) by simp, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simp only [measureReal_def]
  exact le_of_eq (by ring)

/-- One direction of the outer-length comparison. The index and the
inner chord are chosen for the original minimizing ray. -/
def Replacement {N : ℕ} {L : ℝ≥0} (A : Charts N L) (τ σ d e : Pair → ℝ) (r : ℝ) :=
  ∀ x, τ x ≤ σ x + r ∨ ∃ i, ∃ z ∈ A.domain i,
    A.extend i z = x ∧ τ x ≤ σ x + (d z - e z) + r

theorem replace_outside {N : ℕ} {L : ℝ≥0} {A : Charts N L}
    {τ σ d e : Pair → ℝ} {r δ : ℝ} (hδ : 0 ≤ δ) {E : Set Pair}
    (hd : ∀ z ∉ E, d z - e z ≤ δ) (hr : Replacement A τ σ d e r) :
    ∀ x ∉ shadow A E, τ x ≤ σ x + δ + r := by
  intro x hx
  rcases hr x with h|⟨i,z,hz,he,h⟩
  · linarith
  have hn : z ∉ E := fun hm => hx (mem_iUnion.mpr ⟨i,z,⟨hz,hm⟩,he⟩)
  linarith [hd z hn]

#print axioms actual_subset
#print axioms shadow_area
#print axioms replace_outside
end Helmholtz.P1ChordArea
end
