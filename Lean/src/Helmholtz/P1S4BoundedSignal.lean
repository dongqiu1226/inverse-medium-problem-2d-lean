import Helmholtz.P1S4LowLow

/-! Lemma 4.7, C. Construction of the L² output by integration
over an arbitrary finite parameter measure. -/
noncomputable section
open Set Filter Topology MeasureTheory
open Helmholtz.Nontrapping
namespace Helmholtz.P1S4Actual

theorem signal_integral {α : Type} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {S : Set Plane} (hs : IsCompact S) (g : Plane → α → ℂ)
    (hm : Measurable (Function.uncurry g)) (hz : ∀ x ∉ S, ∀ a, g x a = 0)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ x a, ‖g x a‖ ≤ C) :
    (∀ x, Integrable (g x) μ) ∧ ∃ f : Signal, ⇑f =ᵐ[volume] (fun x => ∫ a, g x a ∂μ) ∧
    ‖f‖ ≤ Real.sqrt (volume.real S) * μ.real univ * C := by
  have hg (x) : Integrable (g x) μ :=
    (integrable_const C).mono'
      (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all μ (hb x))
  let F := fun x => ∫ a, g x a ∂μ
  have hF : StronglyMeasurable F := hm.stronglyMeasurable.integral_prod_right'
  have he : S.indicator F = F :=
    Set.indicator_eq_self.2 (by intro x hx; by_contra hn; exact hx (by simp [F,hz x hn]))
  have hbound (x) : ‖F x‖ ≤ μ.real univ*C := by
    refine (norm_integral_le_integral_norm _).trans ?_
    simpa only [integral_const,smul_eq_mul] using
      integral_mono (hg x).norm (integrable_const (C:ℝ)) (hb x)
  have hL : MemLp F 2 volume := by
    rw [← he,memLp_indicator_iff_restrict hs.measurableSet]
    let : IsFiniteMeasure (volume.restrict S) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hs.measure_lt_top⟩
    exact (memLp_const (μ.real univ*C)).mono' hF.aestronglyMeasurable (ae_of_all _ hbound)
  refine ⟨hg,hL.toLp F,hL.coeFn_toLp,?_⟩
  exact P1S4LowLow.output μ hs _ g (by change _ =ᵐ[volume] S.indicator F; rw [he]; exact hL.coeFn_toLp) hc
    (ae_of_all _ fun x => ⟨hg x,ae_of_all μ (hb x)⟩)

#print axioms signal_integral
end Helmholtz.P1S4Actual
end
