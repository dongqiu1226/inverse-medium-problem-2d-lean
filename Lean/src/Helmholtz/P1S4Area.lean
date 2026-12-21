import Helmholtz.P1S4Length

/-! Lemma 4.4, C. Transport of the arc-length measure and the induced
change of variables for Borel integrands. -/
noncomputable section
open Set MeasureTheory Helmholtz.Data
open scoped ENNReal
namespace Helmholtz.P1S4Arc

variable {f : ℝ → Plane} {v : ℝ → ℝ} {s E : Set ℝ}

theorem transport (hs : IsCompact s) (hE : E ⊆ s) (hm : MeasurableSet E)
    (hi : InjOn f E) (hc : ContinuousOn f s) (hf : Measurable f)
    (hv : ∀ x ∈ s, ContinuousAt v x ∧ 0 < v x ∧
      ∃ p : Plane, HasStrictDerivAt f p x ∧ v x = ‖p‖) :
    H.restrict (f '' E) = ((speedMeasure v).restrict E).map f := by
  ext t ht
  rw [Measure.restrict_apply ht,Measure.map_apply hf ht,Measure.restrict_apply (hf ht)]
  have he : t ∩ f '' E = f '' (f ⁻¹' t ∩ E) := by
    ext y
    constructor
    · rintro ⟨hy,x,hx,rfl⟩
      exact ⟨x,⟨hy,hx⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx.1,x,hx.2,rfl⟩
  rw [he]
  exact arc_length hs (inter_subset_right.trans hE) ((hf ht).inter hm)
    (hi.mono inter_subset_right) hc hv

theorem integrate (hs : IsCompact s) (hE : E ⊆ s) (hm : MeasurableSet E)
    (hi : InjOn f E) (hc : ContinuousOn f s) (hf : Measurable f)
    (hv : ∀ x ∈ s, ContinuousAt v x ∧ 0 < v x ∧
      ∃ p : Plane, HasStrictDerivAt f p x ∧ v x = ‖p‖)
    (hvm : Measurable v) {g : Plane → ℝ} (hg : Measurable g) :
    ∫ y in f '' E, g y ∂H = ∫ x in E, v x * g (f x) := by
  rw [transport hs hE hm hi hc hf hv,integral_map hf.aemeasurable hg.aestronglyMeasurable,
    speedMeasure,setIntegral_withDensity_eq_setIntegral_toReal_smul
      hvm.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ hm]
  apply setIntegral_congr_fun hm
  intro x hx
  simp only [ENNReal.toReal_ofReal (hv x (hE hx)).2.1.le,smul_eq_mul]

theorem localize {X : Type} [MeasurableSpace X] {μ : Measure X}
    {S T : Set X} (hs : MeasurableSet S) (ht : MeasurableSet T) (h : T ⊆ S)
    {g : X → ℝ} (hz : ∀ x ∈ S, g x ≠ 0 → x ∈ T) :
    ∫ x in S, g x ∂μ = ∫ x in T, g x ∂μ := by
  have h' : S ∩ T = T := inter_eq_self_of_subset_right h
  calc
    _ = ∫ x in S, T.indicator g x ∂μ := by
      apply setIntegral_congr_fun hs
      intro x hx
      by_cases ht' : x ∈ T
      · simp [ht']
      · have hz' := not_not.mp (mt (hz x hx) ht')
        simp [ht',hz']
    _ = _ := by rw [setIntegral_indicator ht,h']

#print axioms transport
#print axioms integrate
#print axioms localize
end Helmholtz.P1S4Arc
end
