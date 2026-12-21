import Helmholtz.P1Rows

/-! Lemma 4.7 lines 1145–1149, C. High part of a C¹,¹ coefficient,
resolvent composition and Hilbert–Schmidt estimate. -/
noncomputable section
open MeasureTheory Helmholtz.Nontrapping Helmholtz.Scattering Helmholtz.P1Even
open FourierTransform
open scoped SchwartzMap

namespace Helmholtz.P1QRows

def errorConst (β : 𝓢(Plane,ℂ)) (ε M : ℝ) : ℝ := M * P1Even.moment β / ε^2

theorem errorConst_nonneg (β : 𝓢(Plane,ℂ)) (ε : ℝ) {M : ℝ} (hm : 0 ≤ M) :
    0 ≤ errorConst β ε M :=
  div_nonneg (mul_nonneg hm (integral_nonneg fun _ => by positivity)) (sq_nonneg ε)

theorem multiplication (β : 𝓢(Plane,ℂ)) (hb : β 0 = 1) (hs : ∀ y, β (-y) = β y)
    {h ε : ℝ} (hh : 0 < h) (he : 0 < ε)
    (v : Signal) {q : Plane → ℂ} (hv : (v : Plane → ℂ) =ᵐ[volume] q)
    (hi : Integrable q) (hq : Differentiable ℝ q) {M : ℝ} (hm : 0 ≤ M)
    (hd : ∀ x y, ‖fderiv ℝ q y - fderiv ℝ q x‖ ≤ M * ‖y-x‖)
    (θ : Plane → ℂ) (ht : ∀ x, ‖θ x‖ ≤ 1) (hσ : ∀ x, q x ≠ 0 → θ x = 1)
    (Q : Signal →L[ℂ] Signal)
    (hQ : ∀ w, ∀ᵐ x ∂volume, Q w x = (q x - θ x * 𝓕⁻ (P1Low.low β h ε v) x) * w x) :
    ‖Q‖ ≤ errorConst β ε M * h^2 := by
  refine Q.opNorm_le_bound (mul_nonneg (errorConst_nonneg β ε hm) (sq_nonneg _)) ?_
  intro w
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hQ w] with x hx
  rw [hx,norm_mul]
  exact mul_le_mul_of_nonneg_right (even_error β hb hs hh he v hv hi hq hm hd θ ht hσ x)
    (norm_nonneg _)

theorem low_contraction (β : 𝓢(Plane,ℂ)) (hb : ∀ ξ, ‖β ξ‖ ≤ 1)
    {h ε : ℝ} (hh : 0 < h) (he : 0 < ε) (v : Signal)
    (θ : Plane → ℂ) (ht : ∀ x, ‖θ x‖ ≤ 1) (w : Signal)
    (hw : ∀ᵐ x ∂volume, w x = θ x * 𝓕⁻ (P1Low.low β h ε v) x) :
    ‖w‖ ≤ ‖v‖ := by
  let u := (P1Quarter.low_sq β hb h ε v).toLp (P1Low.low β h ε v)
  have hu : ⇑u =ᵐ[volume] P1Low.low β h ε v := (P1Quarter.low_sq β hb h ε v).coeFn_toLp
  have hi : Integrable (⇑u) := (P1Low.low_bound β hh he v).1.congr hu.symm
  have hl : ‖u‖ ≤ ‖𝓕 v‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hu] with ξ hξ
    rw [hξ,P1Low.low,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb _)
  have hphys : ‖w‖ ≤ ‖𝓕⁻ u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [P1Quarter.inverse_rep u hi,hw] with x hx hwx
    have heq : 𝓕⁻ (⇑u) x = 𝓕⁻ (P1Low.low β h ε v) x := by
      rw [Real.fourierInv_eq_fourier_neg,Real.fourierInv_eq_fourier_neg]
      exact Real.fourier_congr_ae hu _
    rw [hx,hwx,heq,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ht _)
  rw [← Lp.norm_fourier_eq (𝓕⁻ u),fourier_fourierInv_eq] at hphys
  rw [Lp.norm_fourier_eq] at hl
  exact hphys.trans hl

variable {ι X Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]

/-- W is the incident synthesis operator, R incorporates k², and
D is the transpose used in the physical angular identity. -/
theorem high_q (b : HilbertBasis ι ℂ X) (V : Plane → X) (f v : Signal)
    (U : X →L[ℂ] Signal) (D : Signal →L[ℂ] Z) (W : Z →L[ℂ] Signal)
    (Q R : Signal →L[ℂ] Signal)
    {h B C A J : ℝ} (hh : 0 < h) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (ha : 0 ≤ A) (hj : 0 ≤ J)
    (hQ : ‖Q‖ ≤ A*h^2) (hR : ‖R‖ ≤ C*h⁻¹)
    (hW : ‖W‖ ≤ B*h^(1/2:ℝ))
    (hD : ‖D‖ = ‖R.comp (Q.comp W)‖)
    (hf : ‖f‖ ≤ ‖v‖)
    (hrow : ∀ᵐ x ∂volume, f x ≠ 0 → ‖V x‖ ≤ J)
    (hU : ∀ i, ∀ᵐ x ∂volume, U (b i) x = f x * inner ℂ (V x) (b i)) :
    ∃ E : ℝ, HasSum (fun i => ‖D (U (b i))‖^2) E ∧
      Real.sqrt E ≤ h^(3/2:ℝ) * ((C*A*B*J)*‖v‖) := by
  obtain ⟨E,hE,he⟩ := P1Rows.column_bound b V f U D hj hrow hU
  refine ⟨E,hE,he.trans ?_⟩
  have hD' : ‖D‖ ≤ C*h⁻¹*(A*h^2*(B*h^(1/2:ℝ))) := by
    rw [hD]
    exact (R.opNorm_comp_le _).trans (mul_le_mul hR
      ((Q.opNorm_comp_le _).trans (mul_le_mul hQ hW (norm_nonneg _) (by positivity)))
      (norm_nonneg _) (by positivity))
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hD' hj) hf (norm_nonneg _)
    (by positivity)).trans_eq ?_
  rw [show (3/2:ℝ) = 1 + 1/2 by norm_num,Real.rpow_add hh,Real.rpow_one]
  field_simp

#print axioms errorConst_nonneg
#print axioms multiplication
#print axioms low_contraction
#print axioms high_q
end Helmholtz.P1QRows
end

