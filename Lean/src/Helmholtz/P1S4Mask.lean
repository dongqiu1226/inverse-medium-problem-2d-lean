import Helmholtz.P1S4Mode
import Helmholtz.P1S4Frequency

/-! Lemma 4.7, C. Exact scaled Fourier cutoff kernels and decay
away from their spatial diagonal in dimension two. -/
noncomputable section
open Set Filter Topology MeasureTheory FourierTransform Helmholtz.Data
open Helmholtz.P1S4Mode Helmholtz.P1S4Frequency
open scoped SchwartzMap Real
namespace Helmholtz.P1S4Mask

def mask (β : 𝓢(Plane,ℂ)) (h : ℝ) (ξ : Plane) := β ((2*π*h) • ξ)

theorem spectrum {p : Plane} {ρ : ℝ} (β : 𝓢(Plane,ℂ))
    (hb : ∀ ξ, β ξ ≠ 0 → ‖p-ξ‖ ≤ ρ) (h : ℝ) :
    ∀ ξ, mask β h ξ ≠ 0 → box h ρ p ξ :=
  fun _ hξ => hb _ hξ

theorem row_exact {h : ℝ} (hh : 0 < h) (β : 𝓢(Plane,ℂ)) (x y : Plane) :
    row (mask β h) x y = (((2*π*h)^2:ℝ)⁻¹:ℝ) •
      𝓕 (β : Plane → ℂ) ((2*π*h)⁻¹ • (y-x)) := by
  let c := 2*π*h
  have hc : 0 < c := by unfold c; positivity
  let f := fun ξ => mode (c⁻¹ • (x-y)) ξ * β ξ
  have he (ξ : Plane) : mode (x-y) ξ * mask β h ξ = f (c • ξ) := by
    simp only [f,mode_eq,real_inner_smul_left,real_inner_smul_right]
    rw [inv_mul_cancel_left₀ hc.ne']
    rfl
  unfold row
  simp_rw [he]
  rw [Measure.integral_comp_smul_of_nonneg volume f _ (hR:=hc.le),finrank_euclideanSpace_fin,
    Real.fourier_eq]
  congr 1
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [f,mode,Circle.smul_def,smul_eq_mul,real_inner_comm ξ,real_inner_smul_left,c]
  rw [← neg_sub x y,real_inner_smul_right,inner_neg_right,mul_neg,neg_neg]

theorem mass {h : ℝ} (hh : 0 < h) (β : 𝓢(Plane,ℂ)) :
    Integrable (mask β h) ∧
      (∫ ξ, ‖mask β h ξ‖) = ((2*π)^2)⁻¹ * (∫ ξ, ‖β ξ‖) * (h^2)⁻¹ := by
  have hc : 0 < 2*π*h := by positivity
  refine ⟨β.integrable.comp_smul hc.ne',?_⟩
  unfold mask
  rw [Measure.integral_comp_smul_of_nonneg volume (fun ξ => ‖β ξ‖) _ (hR:=hc.le),
    finrank_euclideanSpace_fin,smul_eq_mul,mul_pow,mul_inv]
  ring

theorem row_bound {a : Plane → ℂ} (x y : Plane) :
    ‖row a x y‖ ≤ ∫ ξ, ‖a ξ‖ := by
  unfold row
  apply (norm_integral_le_integral_norm _).trans_eq
  simp only [norm_mul,mode_norm,one_mul]

theorem row_continuous (β : 𝓢(Plane,ℂ)) {h : ℝ} (hh : 0 < h) :
    Continuous (Function.uncurry (row (mask β h))) := by
  change Continuous (fun p : Plane × Plane => row (mask β h) p.1 p.2)
  simp only [row_exact hh]
  exact (show Continuous (fun _ : Plane × Plane => (((2*π*h)^2:ℝ)⁻¹:ℝ)) from
    continuous_const).smul ((𝓕 β).continuous.comp
    (show Continuous (fun p : Plane × Plane => (2*π*h)⁻¹ • (p.2-p.1)) by fun_prop))

theorem row_decay (β : 𝓢(Plane,ℂ)) {d : ℝ} (hd : 0 < d) (N : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ h > 0, ∀ x y, d ≤ dist x y →
      ‖row (mask β h) x y‖ ≤ D*h^N := by
  obtain ⟨D,hD,H⟩ := (𝓕 β).decay (N+2) 0
  refine ⟨D*(2*π)^N/d^(N+2),by positivity,?_⟩
  intro h hh x y hxy
  let c := 2*π*h
  have hc : 0 < c := by unfold c; positivity
  have h₀ := H (c⁻¹ • (y-x))
  rw [norm_iteratedFDeriv_zero,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hc.le)] at h₀
  rw [row_exact hh,norm_smul,Real.norm_of_nonneg (by positivity)]
  have hd' : d ≤ ‖y-x‖ := by rw [← dist_eq_norm,dist_comm]; exact hxy
  have h₁ : (c⁻¹ * d)^(N+2) * ‖𝓕 β (c⁻¹ • (y-x))‖ ≤ D :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hd' (by positivity)) _) (norm_nonneg _)).trans h₀
  have h₂ := (le_div_iff₀' (show 0 < (c⁻¹*d)^(N+2) by positivity)).mpr h₁
  apply (mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (c^2)⁻¹ by positivity)).trans_eq
  rw [mul_pow c⁻¹ d,inv_pow,pow_add c]
  unfold c
  rw [mul_pow (2*π) h N]
  field_simp

#print axioms spectrum
#print axioms row_exact
#print axioms mass
#print axioms row_bound
#print axioms row_continuous
#print axioms row_decay
end Helmholtz.P1S4Mask
end
