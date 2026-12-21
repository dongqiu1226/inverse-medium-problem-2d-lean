import WaObservationCost

/-! Lemma 3.1, lines 599–604. Integrate on the full interval. The
exact mass of the polynomial weight removes any open-endpoint
ambiguity in the time Fourier argument. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate RealInnerProductSpace
namespace Helmholtz.WaveWindow.Control

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [InnerProductSpace ℝ X] [IsScalarTower ℝ ℂ X]   [CompleteSpace X]
variable {G : Relation X} {κ T : ℝ} {u v a p q : ℝ → X}

theorem clipped_rhs (hG : SymmetricCore G κ) (h : Flight G u v a p q)
    {M B : ℝ} (ht : 1 ≤ T) (hm : 0 ≤ M)
    (he : ∀ t ∈ Icc (-T) 0, energy u v p t ≤ M^2)
    (hf : ∀ t ∈ Icc (-T) 0, ‖a t + p t‖ ≤ B) (hb : B ≤ M/T) :
    (∫ t in -T..0, ‖clipAcceleration T u v a t + clip T p t‖^2) ≤
      T * (commCost κ*(M/T))^2 := by
  obtain ⟨_,_,ha,hp⟩ := h.continuous_clip T
  have h₁ : Continuous (fun t ↦ ‖(clipAcceleration T u v a + clip T p) t‖^2) :=
    (ha.add hp).norm.pow 2
  have hz : -T ≤ 0 := by linarith
  have h₂ : Continuous (fun _ : ℝ ↦ (commCost κ*(M/T))^2) := continuous_const
  have hy := intervalIntegral.integral_mono_on (μ := volume) hz (h₁.intervalIntegrable _ _)
    (h₂.intervalIntegrable _ _) (fun t h₃ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (commutator_bound hG h ht hm h₃ (he t h₃) (hf t h₃) hb) 2)
  simpa only [Pi.add_apply,intervalIntegral.integral_const,zero_sub,
    neg_neg,smul_eq_mul] using hy

theorem clipped_lhs (hG : SymmetricCore G κ) (h : Flight G u v a p q)
    {M : ℝ} (ht : 0 < T) (hm : 0 ≤ M)
    (he : ∀ t ∈ Icc (-T) 0, energy u v p t ≤ M^2)
    (hl : ∀ t ∈ Icc (-T) 0, M^2/2 ≤ energy u v p t) :
    (M^2/2)*(T/630) ≤
      2*(∫ t in -T..0, energy (clip T u) (clipVelocity T u v) (clip T p) t) +
      T*((8/κ)*(M/T)^2) := by
  obtain ⟨hu,hv,_,hp⟩ := h.continuous_clip T
  have hc : Continuous (energy (clip T u) (clipVelocity T u v) (clip T p)) :=
    (hv.norm.pow 2).add (hu.inner hp)
  have hb : Continuous (fun t ↦ (M^2/2)*(bump T t)^2) := by unfold bump; fun_prop
  have h₁ : Continuous (fun t ↦ 2*energy (clip T u) (clipVelocity T u v) (clip T p) t) :=
    continuous_const.mul hc
  have h₂ : Continuous (fun _ : ℝ ↦ 8/κ*(M/T)^2) := continuous_const
  have hy := intervalIntegral.integral_mono_on (μ := volume) (show -T ≤ 0 by linarith)
    (hb.intervalIntegrable _ _) ((h₁.add h₂).intervalIntegrable _ _)
    (fun t hx ↦ commutator_energy hG h ht hm hx (he t hx) (hl t hx))
  simp only [Pi.add_apply] at hy
  rw [intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,bump_mass ht,zero_sub,neg_neg,smul_eq_mul] at hy
  exact hy

theorem absorb_square {M C : ℝ} (ht : 0 < T) (hm : 0 < M)
    (h : (M^2/2)*(T/630) ≤
      2*(C*(T*(commCost κ * (M/T))^2)) + T*((8/κ)*(M/T)^2)) :
    T^2 ≤ timeSquare κ C := by
  have he := mul_le_mul_of_nonneg_right h (show 0 ≤ 1260*T by positivity)
  have h₁ : 2*(C*(T*(commCost κ * (M/T))^2))*(1260*T) +
      T*(8/κ*(M/T)^2)*(1260*T) = M^2 * timeSquare κ C := by
    unfold timeSquare
    rw [show 8/κ = 8*κ⁻¹ by ring]
    field_simp
    <;> ring
  rw [add_mul,h₁] at he
  exact le_of_mul_le_mul_left (show M^2*T^2 ≤ M^2 * timeSquare κ C by
    convert he using 1 <;> ring) (sq_pos_of_pos hm)

#print axioms clipped_rhs
#print axioms clipped_lhs
#print axioms absorb_square
end Helmholtz.WaveWindow.Control
end
