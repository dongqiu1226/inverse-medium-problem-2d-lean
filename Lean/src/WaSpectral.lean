import Mathlib

/-! Lemma 3.1, lines 583–590. Work with the unitarily conjugated spatial
operator. Its domain may be only the smooth compactly supported test core.
Neither self-adjoint extension nor closedness of this core is required. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate RealInnerProductSpace
namespace Helmholtz.WaveWindow.Control

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [InnerProductSpace ℝ X] [IsScalarTower ℝ ℂ X]   [CompleteSpace X]

abbrev Relation (X : Type*) := X → X → Prop

structure SymmetricCore (G : Relation X) (κ : ℝ) : Prop where
  pos : 0 < κ
  add : ∀ {u p v q}, G u p → G v q → G (u+v) (p+q)
  scale : ∀ (c : ℂ) {u p}, G u p → G (c • u) (c • p)
  empty : G 0 0
  symmetry : ∀ {u p v q}, G u p → G v q → inner ℝ u q = inner ℝ v p
  gap : ∀ {u p}, G u p → κ * ‖u‖^2 ≤ inner ℝ u p

def residual («ω» : ℝ) (u p : X) := p - «ω»^2 • u

def SpectralBound (G : Relation X) (C : ℝ) :=
  ∀ «ω» : ℝ, ∀ u p, G u p →
    (|«ω»| * ‖u‖)^2 + inner ℝ u p ≤ C * ‖residual «ω» u p‖^2

variable {G : Relation X} {κ : ℝ} {u p : X}

theorem energy_split (u p : X) («ω» : ℝ) :
    inner ℝ u p = inner ℝ u (residual «ω» u p) + (|«ω»| * ‖u‖)^2 := by
  rw [residual,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    mul_pow,sq_abs]
  ring

theorem small_parameter (hG : SymmetricCore G κ) (hu : G u p)
    {«ω» : ℝ} (hw : «ω»^2 ≤ κ/2) :
    ‖u‖ ≤ (2/κ)*‖residual «ω» u p‖ := by
  have hk := hG.pos
  by_cases hz : ‖u‖ = 0
  · rw [hz]; positivity
  have h := hG.gap hu
  rw [energy_split u p «ω»,mul_pow,sq_abs] at h
  have he := real_inner_le_norm u (residual «ω» u p)
  rw [div_mul_eq_mul_div, le_div_iff₀ hk]
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg u) (Ne.symm hz))
  nlinarith [mul_le_mul_of_nonneg_right hw (sq_nonneg ‖u‖)]

theorem bound_from_residual {C : ℝ} (hc : 0 ≤ C) {«ω» : ℝ}
    (h₀ : ‖u‖ ≤ C*‖residual «ω» u p‖)
    (h₁ : |«ω»| * ‖u‖ ≤ C*‖residual «ω» u p‖) :
    (|«ω»| * ‖u‖)^2 + inner ℝ u p ≤ (C+2*C^2)*‖residual «ω» u p‖^2 := by
  have hs := pow_le_pow_left₀ (mul_nonneg (abs_nonneg «ω») (norm_nonneg u)) h₁ 2
  have he := (real_inner_le_norm u (residual «ω» u p)).trans
    (mul_le_mul_of_nonneg_right h₀ (norm_nonneg _))
  rw [energy_split u p «ω»]
  nlinarith

#print axioms energy_split
#print axioms small_parameter
#print axioms bound_from_residual
end Helmholtz.WaveWindow.Control
end
