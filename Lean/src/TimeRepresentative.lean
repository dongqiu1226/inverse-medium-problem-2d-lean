import FirstWave

/-!
Lemma 3.1, manuscript lines 594–606. Construct the zero extension and
identify the cyclic Fourier variable used by FirstWave.ft. No assertion
of continuity across either endpoint is made. The same proof applies to
the velocity and gradient Hilbert spaces.
-/
noncomputable section
open MeasureTheory Set Filter FourierTransform
open scoped Real ContDiff
namespace Helmholtz.WaveWindow.FirstWave

namespace TimeRepresentative

variable {X : Type*} [NormedAddCommGroup X]

/-- On a bounded interval no decay assumption is required. -/
theorem zero_extension {T : ℝ} {f : ℝ → X}
    (hf : ContinuousOn f (Icc (-T) 0)) :
    Integrable ((Ioc (-T) 0).indicator f) volume ∧
      MemLp ((Ioc (-T) 0).indicator f) 2 volume := by
  have h₁ : Integrable ((Ioc (-T) 0).indicator f) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      ((hf.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
  have hsq : ContinuousOn (fun t => ‖f t‖ ^ 2) (Icc (-T) 0) := hf.norm.pow 2
  have h₂ : Integrable ((Ioc (-T) 0).indicator (fun t => ‖f t‖ ^ 2)) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      ((hsq.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
  refine ⟨h₁, (memLp_two_iff_integrable_sq_norm h₁.aestronglyMeasurable).mpr ?_⟩
  apply h₂.congr
  filter_upwards with t
  by_cases h : t ∈ Ioc (-T) 0 <;> simp [h]

/-- The representative need only agree almost everywhere, even if f
itself is not measurable outside the closed interval. -/
theorem extension_representative {T : ℝ} {f : ℝ → X}
    (hf : ContinuousOn f (Icc (-T) 0)) :
    ∃ u : Lp (α := ℝ) X 2, Integrable (fun t => u t) volume ∧
      (fun t => u t) =ᵐ[volume] (Ioc (-T) 0).indicator f := by
  obtain ⟨hi, hm⟩ := zero_extension hf
  exact ⟨hm.toLp _, hi.congr hm.coeFn_toLp.symm, hm.coeFn_toLp⟩

section Complex
variable [InnerProductSpace ℂ X] [InnerProductSpace ℝ X]
    [IsScalarTower ℝ ℂ X] [CompleteSpace X]

/-- C. Lines 600–606. This pointwise identity concerns the integral
Fourier transform. In particular the factor 2π is inside the exponent. -/
theorem integral_transform {T : ℝ} {f g : ℝ → X}
    (hg : g =ᵐ[volume] (Ioc (-T) 0).indicator f) (ξ : ℝ) :
    𝓕 g ξ = ft T ξ f := by
  rw [Real.fourier_eq', ft, ← integral_indicator measurableSet_Ioc]
  have eqSpace : (NormedSpace.complexToReal (E := X)) = (inferInstance : NormedSpace ℝ X) := by
    ext r x
    exact IsScalarTower.algebraMap_smul ℂ r x
  rw [eqSpace]
  apply integral_congr_ae
  filter_upwards [hg] with t ht
  rw [ht]
  by_cases h : t ∈ Ioc (-T) 0
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    apply congrArg (fun a : ℂ => a • f t)
    unfold phase «ω»
    apply congrArg Complex.exp
    simp only [Real.inner_apply]
    push_cast
    ring
  · simp [h]

/- A. Isolate the Mathlib L¹ ∩ L² Fourier compatibility call. Both
sides below are functions represented on the whole time line. -/
omit [InnerProductSpace ℝ X] [IsScalarTower ℝ ℂ X] in
theorem lp_agreement (u : Lp (α := ℝ) X 2) (hu : Integrable (fun t => u t) volume) :
    (fun ξ => (𝓕 u : Lp (α := ℝ) X 2) ξ) =ᵐ[volume] 𝓕 (fun t => u t) := by
  have hc : Continuous (𝓕 (⇑u)) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner hu
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 u)).locallyIntegrable (by norm_num)) hc.locallyIntegrable ?_
  intro g gd gc
  have hg : HasCompactSupport (Complex.ofRealCLM ∘ g) := gc.comp_left rfl
  have hd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let t := hg.toSchwartzMap hd
  calc
    _ = Lp.toTemperedDistribution (𝓕 u) t := by simp [t]
    _ = ∫ x, (𝓕 t) x • u x := by
      rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
        Lp.toTemperedDistribution_apply]
    _ = ∫ x, t x • 𝓕 (⇑u) x := by
      simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
        (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner (μ := volume) t.integrable hu
    _ = _ := by simp [t]



/-- C. The former RepresentsTime hypothesis follows from zero extension
and the a.e. identification, without assuming a Parseval inequality. -/
theorem represents_time (T : ℝ) : RepresentsTime X T := by
  intro f hf
  obtain ⟨u, hi, hu⟩ := extension_representative hf
  refine ⟨u, hu, ?_⟩
  filter_upwards [lp_agreement u hi] with ξ hξ
  exact hξ.trans (integral_transform hu ξ)

theorem interval_parseval {T : ℝ} {f : ℝ → X} (hf : ContinuousOn f (Icc (-T) 0)) :
    Integrable (fun ξ => ‖ft T ξ f‖ ^ 2) ∧
    (∫ ξ, ‖ft T ξ f‖ ^ 2) = ∫ t in Ioc (-T) 0, ‖f t‖ ^ 2 :=
  parseval (represents_time T) hf

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [InnerProductSpace ℝ G] [IsScalarTower ℝ ℂ G] [CompleteSpace G]

/-- C. Lines 594–606. Recover the endpoint velocity and gradient, and
also the value if the spatial Poincaré estimate is available. The
threshold is fixed by the two spatial constants before the time curves. -/
theorem terminal_components {I J : Type*}
    (A B : I → X →L[ℂ] ℂ) (D : J → X →L[ℂ] ℂ) (R : J → G →L[ℂ] ℂ)
    {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (spatial : ∀ (k : ℝ) (x y : X) (d : G),
      (∀ i, A i x = B i y) → (∀ j, D j x = R j d) →
      ‖(Complex.I * (k : ℂ)) • x‖ ^ 2 + ‖d‖ ^ 2 ≤ C * ‖y - ((k : ℂ)^2) • x‖ ^ 2)
    {T Y : ℝ} (hT : duration L C ≤ T) (hY : 0 ≤ Y)
    (u v z P : ℝ → X) (p p' : ℝ → G)
    (hu : ContinuousOn u (Icc (-T) 0)) (hv : ContinuousOn v (Icc (-T) 0))
    (hz : ContinuousOn z (Icc (-T) 0)) (hP : ContinuousOn P (Icc (-T) 0))
    (hp : ContinuousOn p (Icc (-T) 0))
    (du : ∀ t ∈ Ioo (-T) 0, HasDerivAt u (v t) t)
    (dv : ∀ t ∈ Ioo (-T) 0, HasDerivAt v (z t) t)
    (dp : ∀ t ∈ Ioo (-T) 0, HasDerivAt p (p' t) t)
    (weak : ∀ i, ∀ t ∈ Icc (-T) 0, A i (u t) = B i (P t))
    (grad : ∀ j, ∀ t ∈ Icc (-T) 0, D j (u t) = R j (p t))
    (poincare : ∀ t ∈ Icc (-T) 0, ‖u t‖ ≤ L * energy v p t)
    (green : ∀ t ∈ Ioo (-T) 0, inner ℝ (p t) (p' t) = inner ℝ (v t) (P t))
    (mass : (∫ t in (-T)..0, ‖z t + P t‖ ^ 2) ≤ Y^2) :
    ‖v 0‖ ≤ Real.sqrt (6*T) * Y ∧
    ‖p 0‖ ≤ Real.sqrt (6*T) * Y ∧
    ‖u 0‖ ≤ L * (Real.sqrt (6*T) * Y) := by
  obtain ⟨ht, hbig⟩ := duration_spec L C T hT
  have ht' : 0 < T := by linarith
  have hE := observe A B D R hC hL spatial ht hbig hY
    (represents_time T) (represents_time T)
    u v z P p p' hu hv hz hP hp du dv dp weak grad poincare green mass
  have he : 0 ≤ energy v p 0 := Real.sqrt_nonneg _
  have hb : energy v p 0 ≤ Real.sqrt (6*T) * Y := by
    apply (sq_le_sq₀ he (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hE
  have h₀ : (0 : ℝ) ∈ Icc (-T) 0 := ⟨neg_nonpos.mpr ht'.le, le_rfl⟩
  refine ⟨le_trans ?_ hb, le_trans ?_ hb,
    (poincare 0 h₀).trans (mul_le_mul_of_nonneg_left hb hL)⟩
  · apply (sq_le_sq₀ (norm_nonneg _) he).mp
    rw [energy_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · apply (sq_le_sq₀ (norm_nonneg _) he).mp
    rw [energy_sq]
    exact le_add_of_nonneg_left (sq_nonneg _)

end Complex

#print axioms zero_extension
#print axioms extension_representative
#print axioms integral_transform
#print axioms lp_agreement
#print axioms represents_time
#print axioms interval_parseval
#print axioms terminal_components

end TimeRepresentative
end Helmholtz.WaveWindow.FirstWave
end
