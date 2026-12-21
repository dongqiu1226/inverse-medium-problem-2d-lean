import WaWindowEstimate

/-! Lemma 3.1, lines 592–606. Uniform time selection and endpoint
observability. The test's velocity and wave residual may both be nonzero
at either endpoint. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate RealInnerProductSpace
namespace Helmholtz.WaveWindow.Control

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [InnerProductSpace ℝ X] [IsScalarTower ℝ ℂ X]   [CompleteSpace X]
variable {G : Relation X} {κ T : ℝ} {u v a p q : ℝ → X}

def Observable (G : Relation X) (T : ℝ) :=
  ∀ u v a p q, Flight G u v a p q → ∀ B : ℝ, 0 ≤ B →
    (∀ t ∈ Icc (-T) 0, ‖a t + p t‖ ≤ B) → ‖v 0‖ ≤ 4*T*B

theorem observe (hG : SymmetricCore G κ) (hP : Parseval X)
    {C : ℝ} (hc : 0 ≤ C) (hr : SpectralBound G C) (ht : 1 ≤ T)
    (ht' : timeSquare κ C < T^2) : Observable G T := by
  have hT : 0 < T := by linarith
  intro u v a p q h B hb hf
  obtain ⟨M,s,hm,hs,hM,he⟩ := energy_max hG h hT
  rcases energy_dichotomy hG h hT hm hb hs hM he hf with hsmall | ⟨hm',hB,hl⟩
  · exact (speed_bound hG h hm (he 0 ⟨by linarith,le_rfl⟩)).trans hsmall
  have hy := clipped_rhs hG h ht hm he hf hB
  have hu := (spectral_time hP hr h hT).trans (mul_le_mul_of_nonneg_left hy hc)
  have hw := (clipped_lhs hG h hT hm he hl).trans
    (add_le_add (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)) le_rfl)
  exact False.elim ((not_lt_of_ge (absorb_square hT hm' hw)) ht')

theorem simultaneous_observation {ι : Type*} {A : Set ι} {B : ℝ}
    {g : ι → Relation X} (hk : 0 < κ) (hb : 0 ≤ B) (hP : Parseval X)
    (hG : ∀ n ∈ A, SymmetricCore (g n) κ)
    (hr : ∀ n ∈ A, HighControl (g n) (transition κ) B) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ n ∈ A, Observable (g n) T := by
  let c := resolventCost κ B
  let C := c+2*c^2
  have hc : 0 ≤ C := spectral_cost_nonneg hk hb
  exact ⟨controlTime κ C,time_at_least_one _ _,fun n hn ↦
    observe (hG n hn) hP hc (all_frequencies (hG n hn) hb (hr n hn))
      (time_at_least_one _ _) (time_large hk hc)⟩

#print axioms observe
#print axioms simultaneous_observation
end Helmholtz.WaveWindow.Control
end
