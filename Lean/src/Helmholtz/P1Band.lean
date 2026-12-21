import Helmholtz.P1QRows
import Helmholtz.P1Transpose

/-! Lemma 4.7, lines 1122–1149, C. The data space is the L² space on
the energy interval with values in square-summable columns. A physical
column identity is sufficient for both error estimates. -/
noncomputable section
open MeasureTheory Helmholtz.Nontrapping Helmholtz.Scattering Helmholtz.P1Transpose
open FourierTransform
open scoped SchwartzMap
namespace Helmholtz.P1Band

variable {ι Z : Type*} [NormedAddCommGroup Z]

abbrev Columns (ι Z : Type*) [NormedAddCommGroup Z] := lp (fun _ : ι => Z) 2

theorem columns (f : Columns ι Z) : HasSum (fun i => ‖f i‖ ^ 2) (‖f‖ ^ 2) := by
  simpa using lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) f

theorem quarter_dom (v : Signal) (hv : Integrable (MeasuredFamily.quarterDensity v)) :
    ‖v‖ ≤ MeasuredFamily.quarter v := by
  unfold MeasuredFamily.quarter
  apply (Real.le_sqrt (norm_nonneg _) (integral_nonneg (fun _ => by
    unfold MeasuredFamily.quarterDensity; positivity))).mpr
  rw [← Lp.norm_fourier_eq v,signal_energy]
  refine integral_mono ((Lp.memLp (𝓕 v)).norm.integrable_sq) hv ?_
  intro ξ
  change ‖(𝓕 v : Signal) ξ‖^2 ≤ (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (1 / 4 : ℝ) * _
  exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_rpow (by exact le_add_of_nonneg_right (sq_nonneg _)) (by norm_num))

theorem integrated [InnerProductSpace ℂ Z] {μ : Measure ℝ} [IsFiniteMeasure μ] (f : Lp (Columns ι Z) 2 μ)
    {A : ℝ} (ha : 0 ≤ A) (hp : ∀ᵐ e ∂μ, ‖f e‖ ≤ A) :
    ‖f‖ ≤ Real.sqrt (μ.real Set.univ) * A := by
  have he : ‖f‖ ^ 2 = ∫ e, ‖f e‖ ^ 2 ∂μ := by
    have h := congr_arg RCLike.re (L2.inner_def (𝕜 := ℂ) f f)
    rw [← integral_re] at h
    · simp only [← norm_sq_eq_re_inner] at h
      exact h
    · exact L2.integrable_inner f f
  apply le_of_sq_le_sq _ (by positivity)
  rw [he,mul_pow,Real.sq_sqrt (by positivity)]
  have hi := integral_mono_ae ((Lp.memLp f).norm.integrable_sq) (integrable_const (A^2))
    (hp.mono fun e he' => pow_le_pow_left₀ (norm_nonneg _) he' 2)
  simpa only [integral_const,smul_eq_mul] using hi

variable {X : Type*} [MeasurableSpace X] {σ : Measure X}
    {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- The angular output uses the bilinear transpose of the resolvent
composition. Each angular column is an actual L² vector. -/
theorem integrated_v (z : Lp (Columns ι (Lp ℂ 2 σ)) 2 μ)
    (β : 𝓢(Plane,ℂ)) (hb : ∀ ξ, ‖β ξ‖ ≤ 1)
    (hs : ∀ ξ, ‖ξ‖ ≤ 1 → β ξ = 1)
    {h ε R A : ℝ} (hh : 0 < h) (he : 0 < ε) (hr : 0 ≤ R) (ha : 0 ≤ A)
    (v : Signal) (hq : Integrable (MeasuredFamily.quarterDensity v))
    (θ : Plane → ℂ) (hm : Measurable θ) (ht : ∀ x, ‖θ x‖ ≤ 1)
    (hθ : ∀ᵐ x ∂volume, v x ≠ 0 → θ x = 1)
    (b : HilbertBasis ι ℂ (Lp ℂ 2 σ))
    (hp : ∀ᵐ e ∂μ, ∃ (V : Plane → Lp ℂ 2 σ) (U D : Lp ℂ 2 σ →L[ℂ] Signal),
      ‖D‖ ≤ A*h^(1+7/16:ℝ) ∧
      (∀ᵐ x ∂volume, v x ≠ 0 ∨ θ x ≠ 0 → ‖V x‖ ≤ R) ∧
      (∀ i, ∀ᵐ x ∂volume, U (b i) x =
        (v x - θ x * 𝓕⁻ (P1Low.low β h ε v) x) * inner ℂ (V x) (b i)) ∧
      ∀ i, z e i = transpose D (U (b i))) :
    ‖z‖ ≤ h^(1+7/16:ℝ) * h^(1/4:ℝ) *
      ((Real.sqrt (μ.real Set.univ) * (2*A*R/ε^(1/4:ℝ))) * MeasuredFamily.quarter v) := by
  rw [show ∀ a b c d : ℝ, a * (b*c*d) = b * (a * (c*d)) by intros; ring]
  have hq' := (norm_nonneg _).trans (quarter_dom v hq)
  refine integrated z (by positivity) ?_
  filter_upwards [hp] with e he'
  obtain ⟨V,U,D,hd,hrow,hu,hz⟩ := he'
  obtain ⟨F,hF,hf⟩ := P1Rows.high_v β hb hs hh he hr ha v hq θ hm ht hθ b V U
    (transpose D) (by rwa [transpose_norm]) hrow hu
  have hcol := columns (z e)
  simp_rw [hz] at hcol
  rwa [hF.unique hcol,Real.sqrt_sq (norm_nonneg _)] at hf

theorem integrated_q (z : Lp (Columns ι (Lp ℂ 2 σ)) 2 μ)
    (β : 𝓢(Plane,ℂ)) (hb : ∀ ξ, ‖β ξ‖ ≤ 1) (h0 : β 0 = 1)
    (hs : ∀ y, β (-y) = β y)
    {h ε B C J : ℝ} (hh : 0 < h) (he : 0 < ε)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hj : 0 ≤ J)
    (v f : Signal) (hv : Integrable (MeasuredFamily.quarterDensity v))
    (θ : Plane → ℂ) (ht : ∀ x, ‖θ x‖ ≤ 1)
    (hf : ∀ᵐ x ∂volume, f x = θ x * 𝓕⁻ (P1Low.low β h ε v) x)
    (g : Signal) {q : Plane → ℂ} (hg : (g : Plane → ℂ) =ᵐ[volume] q)
    (hi : Integrable q) (hq : Differentiable ℝ q) {M : ℝ} (hm : 0 ≤ M)
    (hd : ∀ x y, ‖fderiv ℝ q y - fderiv ℝ q x‖ ≤ M * ‖y-x‖)
    (hσ : ∀ x, q x ≠ 0 → θ x = 1)
    (Q : Signal →L[ℂ] Signal)
    (hQ : ∀ w, ∀ᵐ x ∂volume, Q w x = (q x - θ x * 𝓕⁻ (P1Low.low β h ε g) x) * w x)
    (b : HilbertBasis ι ℂ (Lp ℂ 2 σ))
    (hp : ∀ᵐ e ∂μ, ∃ (V : Plane → Lp ℂ 2 σ) (U W : Lp ℂ 2 σ →L[ℂ] Signal)
      (R : Signal →L[ℂ] Signal),
      ‖R‖ ≤ C*h⁻¹ ∧ ‖W‖ ≤ B*h^(1/2:ℝ) ∧
      (∀ᵐ x ∂volume, f x ≠ 0 → ‖V x‖ ≤ J) ∧
      (∀ i, ∀ᵐ x ∂volume, U (b i) x = f x * inner ℂ (V x) (b i)) ∧
      ∀ i, z e i = transpose (R.comp (Q.comp W)) (U (b i))) :
    ‖z‖ ≤ h^(3/2:ℝ) * ((Real.sqrt (μ.real Set.univ) *
      (C*P1QRows.errorConst β ε M*B*J)) * MeasuredFamily.quarter v) := by
  rw [show ∀ a b c d : ℝ, a * (b*c*d) = b * (a * (c*d)) by intros; ring]
  have hq' := quarter_dom v hv
  have hq'' := (norm_nonneg _).trans hq'
  have ha := P1QRows.errorConst_nonneg β ε hm
  have hqop := P1QRows.multiplication β h0 hs hh he g hg hi hq hm hd θ ht hσ Q hQ
  have hlow := P1QRows.low_contraction β hb hh he v θ ht f hf
  refine integrated z (by positivity) ?_
  filter_upwards [hp] with e he'
  obtain ⟨V,U,W,R,hR,hW,hrow,hu,hz⟩ := he'
  obtain ⟨F,hF,hf'⟩ := P1QRows.high_q b V f v U (transpose (R.comp (Q.comp W)))
    W Q R hh hB hC ha hj hqop hR hW (transpose_norm _) hlow hrow hu
  have hcol := columns (z e)
  simp_rw [hz] at hcol
  rw [hF.unique hcol,Real.sqrt_sq (norm_nonneg _)] at hf'
  exact hf'.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq'
    (by positivity)) (by positivity))

#print axioms integrated_v
#print axioms integrated_q
#print axioms columns
#print axioms quarter_dom
#print axioms integrated
end Helmholtz.P1Band
end
