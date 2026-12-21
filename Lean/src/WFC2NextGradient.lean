import WFC2NextMass

/-! First-order Plancherel on the disk. Differentiate along 1 and i
separately before recombining. No endpoint regularity is needed. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits

theorem local_power (φ : C(ℂ,ℝ)) {h : ℝ} (hh : 0 < h) (u : Waves area) :
    Integrable (power φ h u) volume ∧
      (∫ ξ, power φ h u ξ) = (2*π*h)^2 * ‖spatial φ u‖^2 := by
  have he : power 1 h (spatial φ u) = power φ h u := by
    funext ξ
    simp only [power,sample_spatial]
  rw [← he]
  exact sample_mass hh (spatial φ u)

theorem kinetic_weight {φ : C(ℂ,ℝ)} {D : Set ℂ} {u a b : Waves area}
    (hd : closure D ⊆ Metric.ball (0:ℂ) 4)
    (ha : DerivativeOn D u a 1) (hb : DerivativeOn D u b Complex.I)
    (hs : ContDiff ℝ ∞ φ) (ht : tsupport φ ⊆ D) {h : ℝ} (hh : 0 < h) :
    (fun ξ => ‖ξ‖^2 * power φ h u ξ) =
      fun ξ => h^2 * (power 1 h (gradTerm φ hs u a 1) ξ +
        power 1 h (gradTerm φ hs u b Complex.I) ξ) := by
  funext ξ
  have h₁ : inner ℝ (1:ℂ) ξ = ξ.re := by simp [Complex.inner]
  have h₂ : inner ℝ Complex.I ξ = ξ.im := by simp [Complex.inner]
  have h₃ : ‖ξ‖^2 = ξ.re^2 + ξ.im^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    ring
  simp only [power,gradient_sample hd ha hs ht,gradient_sample hd hb hs ht,h₁,h₂,h₃,
    norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  field_simp
  <;> ring

theorem disk_gradient : GradientPlancherel := by
  intro h hh D _ hd u a b ha hb φ hs ht
  obtain ⟨hi,hm⟩ := local_power φ hh u
  obtain ⟨hx,hex⟩ := sample_mass hh (gradTerm φ hs u a 1)
  obtain ⟨hy,hey⟩ := sample_mass hh (gradTerm φ hs u b Complex.I)
  rw [kinetic_weight hd ha hb hs ht hh]
  refine ⟨hi,(hx.add hy).const_mul _,hm,?_⟩
  rw [integral_const_mul,integral_add hx hy,hex,hey]
  ring

#print axioms disk_gradient
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
