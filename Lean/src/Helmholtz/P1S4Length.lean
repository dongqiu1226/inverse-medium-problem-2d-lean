import Helmholtz.P1S4Distort

/-! Lemma 4.4, C. Arc-length formula for a regular plane curve on
a measurable set of injectivity inside a compact parameter domain.
The argument uses local bi-Lipschitz distortion and Borel additivity,
including for images not contained in a single interval. -/
noncomputable section
open Set Filter Topology MeasureTheory Helmholtz.Data
open scoped ENNReal
namespace Helmholtz.P1S4Arc

variable {f : ℝ → Plane} {v : ℝ → ℝ} {s E : Set ℝ} {k : ℝ}

theorem Close.add {x y u w : ℝ≥0∞} (h : Close k x y) (g : Close k u w) :
    Close k (x+u) (y+w) :=
  ⟨by rw [mul_add]; exact add_le_add h.1 g.1,
    by rw [mul_add]; exact add_le_add h.2 g.2⟩

theorem Close.squeeze {x y : ℝ≥0∞} (h : ∀ k : ℝ, 1 < k → Close k x y) : x = y := by
  have lim (z : ℝ≥0∞) : Tendsto (fun k : ℝ => ENNReal.ofReal k * z)
      (𝓝[>] (1 : ℝ)) (𝓝 z) := by
    have ht : Tendsto ENNReal.ofReal (𝓝[>] (1 : ℝ)) (𝓝 1) := by
      simpa using (ENNReal.continuous_ofReal.continuousWithinAt
        (x := (1:ℝ)) (s := Ioi 1)).tendsto
    simpa using ENNReal.Tendsto.mul_const ht (b := z) (Or.inl one_ne_zero)
  exact le_antisymm (ge_of_tendsto (lim y) (eventually_mem_nhdsWithin.mono
    (fun k hk => (h k hk).1))) (ge_of_tendsto (lim x) (eventually_mem_nhdsWithin.mono
      (fun k hk => (h k hk).2)))

theorem join {u : Set ℝ} (hc : ContinuousOn f E) (hi : InjOn f E) (hm : MeasurableSet E)
    (hu : MeasurableSet u)
    (h₁ : Close k (H (f '' (E ∩ u))) (speedMeasure v (E ∩ u)))
    (h₂ : Close k (H (f '' (E \ u))) (speedMeasure v (E \ u))) :
    Close k (H (f '' E)) (speedMeasure v E) := by
  have hd : Disjoint (E ∩ u) (E \ u) := disjoint_left.mpr fun _ h₁ h₂ => h₂.2 h₁.2
  have hi' : Disjoint (f '' (E ∩ u)) (f '' (E \ u)) := by
    rw [disjoint_iff_inter_eq_empty,← hi.image_inter inter_subset_left sdiff_subset,
      hd.inter_eq,image_empty]
  have hm' := (hm.diff hu).image_of_continuousOn_injOn (hc.mono sdiff_subset)
    (hi.mono sdiff_subset)
  have h := h₁.add h₂
  rwa [← measure_union hi' hm',← image_union,← measure_union hd (hm.diff hu),
    inter_union_sdiff] at h

theorem arc_length (hs : IsCompact s) (hE : E ⊆ s) (hm : MeasurableSet E)
    (hi : InjOn f E) (hc : ContinuousOn f s)
    (hv : ∀ x ∈ s, ContinuousAt v x ∧ 0 < v x ∧
      ∃ p : Plane, HasStrictDerivAt f p x ∧ v x = ‖p‖) :
    H (f '' E) = speedMeasure v E := by
  apply Close.squeeze
  intro k hk
  let P : Set ℝ → Prop := fun t => ∃ u, t ⊆ u ∧ MeasurableSet u ∧
    ∀ A ⊆ u, A ⊆ E → MeasurableSet A → Close k (H (f '' A)) (speedMeasure v A)
  have hP : P s := by
    refine hs.induction_on (p := P) ?_ ?_ ?_ ?_
    · refine ⟨∅,Subset.refl _,MeasurableSet.empty,?_⟩
      intro A hA _ _
      simp [subset_empty_iff.mp hA,Close]
    · rintro S T hst ⟨u,hu,hm',h⟩
      exact ⟨u,hst.trans hu,hm',h⟩
    · rintro S T ⟨u,hu,mu,h₁⟩ ⟨t,ht,mt,h₂⟩
      refine ⟨u ∪ t,union_subset_union hu ht,mu.union mt,?_⟩
      intro A hA hAE mA
      refine join (hc.mono (hAE.trans hE)) (hi.mono hAE) mA mu
        (h₁ _ inter_subset_right (inter_subset_left.trans hAE) (mA.inter mu))
        (h₂ _ ?_ (sdiff_subset.trans hAE) (mA.diff mu))
      exact fun _ ha => (hA ha.1).resolve_left ha.2
    · intro x hx
      obtain ⟨hcont,hpos,p,hd,hp⟩ := hv x hx
      obtain ⟨U,hU,a,b,hb,h⟩ := compare hd hp hpos hcont hk
      obtain ⟨t,ht,ho,hx'⟩ := mem_nhds_iff.mp hU
      refine ⟨t,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx'),t,Subset.refl _,
        ho.measurableSet,?_⟩
      exact fun A hA hAE mA => (h.mono (hA.trans ht)).close mA (hi.mono hAE) hk hb
  obtain ⟨u,hu,-,h⟩ := hP
  exact h E (hE.trans hu) (Subset.refl _) hm

#print axioms Close.add
#print axioms Close.squeeze
#print axioms join
#print axioms arc_length
end Helmholtz.P1S4Arc
end
