import WaSpectral

/-! Lemma 3.1, lines 584–590. Pick one transition frequency before
the medium and before the time test. The low frequencies include zero. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ComplexConjugate RealInnerProductSpace
namespace Helmholtz.WaveWindow.Control

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [InnerProductSpace ℝ X] [IsScalarTower ℝ ℂ X]   [CompleteSpace X]

def HighControl (G : Relation X) (r C : ℝ) :=
  ∀ ω : ℝ, r ≤ |ω| → ∀ u p, G u p → |ω| * ‖u‖ ≤ C * ‖residual ω u p‖

def transition (κ : ℝ) := min 1 (Real.sqrt (κ/2))

def resolventCost (κ B : ℝ) := 2/κ + B/transition κ

theorem transition_pos {κ : ℝ} (hk : 0 < κ) : 0 < transition κ :=
  lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))

theorem transition_small {κ ω : ℝ} (hk : 0 < κ) (hw : |ω| ≤ transition κ) :
    ω^2 ≤ κ/2 := by
  have h := pow_le_pow_left₀ (abs_nonneg ω)
    (hw.trans (min_le_right _ _)) 2
  rwa [sq_abs,Real.sq_sqrt (by positivity)] at h

theorem all_frequencies {G : Relation X} {κ B : ℝ}
    (hG : SymmetricCore G κ) (hb : 0 ≤ B)
    (hh : HighControl G (transition κ) B) :
    let C := resolventCost κ B
    SpectralBound G (C+2*C^2) := by
  have hk := hG.pos
  have hr := transition_pos hk
  let C := resolventCost κ B
  have hc : 0 ≤ C := by unfold C resolventCost; positivity
  have h₀ : 2/κ ≤ C := le_add_of_nonneg_right (by positivity)
  have h₁ : B/transition κ ≤ C := le_add_of_nonneg_left (by positivity)
  have h₂ : B ≤ C := le_trans (by
    rw [le_div_iff₀ hr]
    exact mul_le_of_le_one_right hb (min_le_left _ _)) h₁
  change SpectralBound G (C+2*C^2)
  intro ω u p hu
  rcases le_total |ω| (transition κ) with hw | hw
  · have h := (small_parameter hG hu (transition_small hk hw)).trans
      (mul_le_mul_of_nonneg_right h₀ (norm_nonneg _))
    exact bound_from_residual hc h
      ((mul_le_of_le_one_left (norm_nonneg _) (hw.trans (min_le_left _ _))).trans h)
  have h := hh ω hw u p hu
  have h' : ‖u‖ ≤ B/transition κ * ‖residual ω u p‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hr,mul_comm ‖u‖]
    exact (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans h
  exact bound_from_residual hc
    (h'.trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)))
    (h.trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)))

theorem spectral_cost_nonneg {κ B : ℝ} (hk : 0 < κ) (hb : 0 ≤ B) :
    0 ≤ resolventCost κ B + 2*(resolventCost κ B)^2 := by
  have hr := transition_pos hk
  unfold resolventCost
  positivity

#print axioms transition_pos
#print axioms transition_small
#print axioms all_frequencies
#print axioms spectral_cost_nonneg
end Helmholtz.WaveWindow.Control
end
