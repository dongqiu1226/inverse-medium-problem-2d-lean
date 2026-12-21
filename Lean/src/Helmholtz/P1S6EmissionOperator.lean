import Helmholtz.P1S6Symmetric

/-! Lemma 6.3, lines 2513–2555. Class C. Continuous kernels act on every L² input by an actual continuous response. Density and the Riesz representative avoid extending point evaluations to L². -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {A F : Waves μ →L[ℂ] Waves μ} {T : Kernel Ω} {B : Ω → Ω → ℂ}

theorem kernel_complete (hd : DenseRange (embed μ))
    (ha : Represents μ A (fun x y => T x y)) (g : Waves μ) :
    A g = embed μ (response μ T g) := by
  suffices h : A = herglotz μ (row μ T) by rw [h];rfl
  apply ContinuousLinearMap.ext
  refine congrFun (hd.equalizer A.continuous (herglotz μ (row μ T)).continuous ?_)
  funext f
  change A (embed μ f) = embed μ (response μ T (embed μ f))
  apply Lp.ext
  filter_upwards [ha f,embed_ae μ (response μ T (embed μ f))] with x h₁ h₂
  rw [h₁,h₂,response_eq]
  apply integral_congr_ae
  filter_upwards [embed_ae μ f] with y hy
  rw [hy]

theorem test_L1 (μ : Measure Ω) [IsFiniteMeasure μ] (f : C(Ω,ℂ)) :
    (∫ y, ‖f y‖ ∂μ) ≤ ‖embed μ 1‖ * ‖embed μ f‖ := by
  let g : C(Ω,ℂ) := ⟨fun y => (‖f y‖:ℂ),Complex.continuous_ofReal.comp f.continuous.norm⟩
  have hg : ‖embed μ g‖ = ‖embed μ f‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [embed_energy,embed_energy]
    simp [g]
  have he : inner ℂ (embed μ 1) (embed μ g) = ((∫ y, ‖f y‖ ∂μ : ℝ):ℂ) := by
    rw [L2.inner_def,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [embed_ae μ 1,embed_ae μ g] with y h₁ h₂
    rw [h₁,h₂]
    simp [g,RCLike.inner_apply]
  have h := norm_inner_le_norm (𝕜:=ℂ) (embed μ 1) (embed μ g)
  rw [he,hg,Complex.norm_real,Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))] at h
  exact h

theorem dense_bound {C : ℝ} (hd : DenseRange (embed μ)) (hc : 0 ≤ C)
    (h : ∀ f : C(Ω,ℂ), ‖A (embed μ f)‖ ≤ C * ‖embed μ f‖) : ‖A‖ ≤ C := by
  apply opNorm_le_bound A hc
  have hs : IsClosed {g | ‖A g‖ ≤ C*‖g‖} :=
    isClosed_le A.continuous.norm (continuous_const.mul continuous_norm)
  intro g
  exact closure_minimal (s:=Set.range (embed μ)) (fun _ ⟨f,hf⟩ => hf ▸ h f) hs (hd g)

#print axioms kernel_complete
#print axioms test_L1
#print axioms dense_bound
end Helmholtz.Instability.P1HS

