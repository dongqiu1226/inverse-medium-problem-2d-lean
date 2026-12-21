import WaEnergy

/-! Lemma 3.1, lines 599–604. Use the uniform temporal norm of the
forcing. This suffices to construct the entire lift by duality and
avoids assuming a time trace for a weak solution. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate RealInnerProductSpace
namespace Helmholtz.WaveWindow.Control

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [InnerProductSpace ℝ X] [IsScalarTower ℝ ℂ X]   [CompleteSpace X]
variable {G : Relation X} {κ T : ℝ} {u v a p q : ℝ → X}

theorem energy_variation (hG : SymmetricCore G κ) (h : Flight G u v a p q)
    {M B : ℝ} (hm : 0 ≤ M) (hb : 0 ≤ B)
    (he : ∀ t ∈ Icc (-T) 0, energy u v p t ≤ M^2)
    (hf : ∀ t ∈ Icc (-T) 0, ‖a t + p t‖ ≤ B)
    {s t : ℝ} (hs : s ∈ Icc (-T) 0) (ht : t ∈ Icc (-T) 0) :
    energy u v p s - energy u v p t ≤ 2*M*B*T := by
  have hder (r : ℝ) (hr : r ∈ Icc (-T) 0) :
      ‖fderiv ℝ (energy u v p) r‖ ≤ 2*M*B := by
    have hi := energy_derivative hG h r
    rw [← norm_deriv_eq_norm_fderiv,hi.deriv,norm_mul,Real.norm_eq_abs (2:ℝ),
      abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((norm_inner_le_norm _ _).trans
        (mul_le_mul (speed_bound hG h hm (he r hr)) (hf r hr) (norm_nonneg _) hm))
      (by norm_num)
  have hd : ∀ r ∈ Icc (-T) 0, DifferentiableAt ℝ (energy u v p) r :=
    fun r _ ↦ (energy_derivative hG h r).differentiableAt
  have hvs := (convex_Icc (-T) (0:ℝ)).norm_image_sub_le_of_norm_fderiv_le hd hder ht hs
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at hvs
  have hst : |s-t| ≤ T := by
    rw [abs_le]
    exact ⟨by linarith [hs.1,ht.2],by linarith [hs.2,ht.1]⟩
  exact (le_trans (le_abs_self _) hvs).trans (mul_le_mul_of_nonneg_left hst (by positivity))

theorem energy_dichotomy (hG : SymmetricCore G κ) (h : Flight G u v a p q)
    {M B s : ℝ} (ht : 0 < T) (hm : 0 ≤ M) (hb : 0 ≤ B)
    (hs : s ∈ Icc (-T) 0) (hM : energy u v p s = M^2)
    (he : ∀ t ∈ Icc (-T) 0, energy u v p t ≤ M^2)
    (hf : ∀ t ∈ Icc (-T) 0, ‖a t + p t‖ ≤ B) :
    M ≤ 4*T*B ∨
      (0 < M ∧ B ≤ M/T ∧ ∀ t ∈ Icc (-T) 0, M^2/2 ≤ energy u v p t) := by
  by_cases hsmall : M ≤ 4*T*B
  · exact Or.inl hsmall
  have hx : 4*T*B < M := lt_of_not_ge hsmall
  have htb := mul_nonneg ht.le hb
  refine Or.inr ⟨by nlinarith,(le_div_iff₀ ht).mpr (by nlinarith),?_⟩
  intro t h₁
  have h₂ := energy_variation hG h hm hb he hf hs h₁
  rw [hM] at h₂
  nlinarith [mul_le_mul_of_nonneg_left hx.le hm]

#print axioms energy_variation
#print axioms energy_dichotomy
end Helmholtz.WaveWindow.Control
end
