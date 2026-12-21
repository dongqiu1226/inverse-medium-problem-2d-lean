import WaFourier

/-! Lemma 3.1, lines 598–601. Test the resolvent bound at every time
frequency, including j=0. Polarization of Parseval recovers the
potential term directly, without differentiating the medium. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate RealInnerProductSpace
namespace Helmholtz.WaveWindow.Control

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [InnerProductSpace ℝ X] [IsScalarTower ℝ ℂ X]   [CompleteSpace X]
variable {G : Relation X} {κ T : ℝ} {u v a p q : ℝ → X}

theorem mode_velocity (h : Flight G u v a p q) (ht : 0 < T) (j : ℤ) :
    moment T j (clipVelocity T u v) =
      (Complex.I * (omega T j:ℂ)) • moment T j (clip T u) := by
  obtain ⟨hu,hv,_⟩ := h.continuous_clip T
  obtain ⟨h₁,h₂,_⟩ := clip_endpoints u v ht
  exact moment_derivative T j (h.der_clip T) hu hv h₁ h₂

theorem mode_residual (h : Flight G u v a p q) (ht : 0 < T) (j : ℤ) :
    moment T j (clipAcceleration T u v a + clip T p) =
      residual (omega T j) (moment T j (clip T u)) (moment T j (clip T p)) := by
  obtain ⟨_,hv,ha,hp⟩ := h.continuous_clip T
  obtain ⟨_,_,h₁,h₂⟩ := clip_endpoints u v ht
  rw [moment_add T j ha hp,moment_derivative T j (h.der_speed T) hv ha h₁ h₂,
    mode_velocity h ht j,smul_smul]
  have he (s : ℝ) : Complex.I*(s:ℂ)*(Complex.I*(s:ℂ)) = -((s^2:ℝ):ℂ) := by
    push_cast
    calc
      _ = Complex.I^2 * (s:ℂ)^2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  rw [he,neg_smul,show ∀ (s : ℝ) (x : X), (s:ℂ) • x = s • x from
    fun s x ↦ algebraMap_smul ℂ s x,residual]
  abel

theorem mode_inequality {C : ℝ} (hr : SpectralBound G C)
    (h : Flight G u v a p q) (ht : 0 < T) (j : ℤ) :
    ‖moment T j (clipVelocity T u v)‖^2 +
        inner ℝ (moment T j (clip T u)) (moment T j (clip T p)) ≤
      C*‖moment T j (clipAcceleration T u v a + clip T p)‖^2 := by
  rw [mode_velocity h ht j,norm_smul,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs,mode_residual h ht j]
  exact hr _ _ _ (moment_in_core h T j)

theorem Parseval.norm (hp : Parseval X) (ht : 0 < T)
    {f : ℝ → X} (hf : Continuous f) :
    HasSum (fun j : ℤ ↦ ‖moment T j f‖^2) (T * ∫ t in -T..0, ‖f t‖^2) := by
  simpa only [real_inner_self_eq_norm_sq] using hp T ht f f hf hf

theorem spectral_time (hf : Parseval X) {C : ℝ} (hr : SpectralBound G C)
    (h : Flight G u v a p q) (ht : 0 < T) :
    (∫ t in -T..0, energy (clip T u) (clipVelocity T u v) (clip T p) t) ≤
      C * ∫ t in -T..0, ‖clipAcceleration T u v a t + clip T p t‖^2 := by
  obtain ⟨hu,hv,ha,hp⟩ := h.continuous_clip T
  have he := (hf.norm ht hv).add (hf T ht _ _ hu hp)
  have hy := (hf.norm ht (ha.add hp)).mul_left C
  have H := hasSum_le (mode_inequality hr h ht) he hy
  erw [← mul_add,← intervalIntegral.integral_add
    ((hv.norm.pow 2).intervalIntegrable _ _) ((hu.inner hp).intervalIntegrable _ _),
    mul_left_comm C T] at H
  exact le_of_mul_le_mul_left H ht

#print axioms mode_velocity
#print axioms mode_residual
#print axioms mode_inequality
#print axioms Parseval.norm
#print axioms spectral_time
end Helmholtz.WaveWindow.Control
end
