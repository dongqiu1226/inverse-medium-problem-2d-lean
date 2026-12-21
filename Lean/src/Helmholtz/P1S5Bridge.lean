import Mathlib

/-!
Class C. Lemma 5.9, source/main.tex 3011–3019, 3072–3081.
A segment formula persists through angular differentiation. The
new integrands are measurable as pointwise limits. At no point do
we use joint smoothness across the vertical directions.
-/
noncomputable section
namespace Helmholtz.P1S5Cone
open Real Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 1250000

abbrev segMeasure := (volume : Measure ℝ).restrict (Ioc (0:ℝ) 1)

theorem segment_integrable {f : ℝ → ℂ} {C : ℝ}
    (hf : AEStronglyMeasurable f segMeasure) (hc : ∀ x ∈ Icc (0:ℝ) 1, ‖f x‖ ≤ C) :
    Integrable f segMeasure := by
  refine (integrable_const C).mono' hf ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hc x (Ioc_subset_Icc_self hx)

theorem segment_norm {f : ℝ → ℂ} {C : ℝ}
    (hc : ∀ x ∈ Icc (0:ℝ) 1, ‖f x‖ ≤ C) :
    ‖∫ x, f x ∂segMeasure‖ ≤ C := by
  have hm : ∀ᵐ x ∂segMeasure, ‖f x‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hc x (Ioc_subset_Icc_self hx)
  refine (norm_integral_le_of_norm_le_const hm).trans_eq ?_
  simp [segMeasure,Measure.real]

theorem segment_meas {f g : ℝ → ℝ → ℂ}
    (hf : ∀ θ, AEStronglyMeasurable (f θ) segMeasure)
    (hd : ∀ x ∈ Icc (0:ℝ) 1, ∀ θ, HasDerivAt (fun s => f s x) (g θ x) θ)
    (θ : ℝ) : AEStronglyMeasurable (g θ) segMeasure := by
  let t := fun i : ℕ => (1:ℝ)/((i:ℝ)+1)
  have ht : Tendsto t atTop (𝓝[≠] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun i => by simp [t]; positivity⟩
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (f:=fun i x => (t i)⁻¹ • (f (θ+t i) x - f θ x))
    (fun i => ((hf (θ+t i)).sub (hf θ)).const_smul ((t i)⁻¹))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact (hd x (Ioc_subset_Icc_self hx) θ).tendsto_slope_zero.comp ht

theorem segment_stack {L : ℕ} {f : ℕ → ℝ → ℂ} {g : ℕ → ℝ → ℝ → ℂ}
    (hm : ∀ θ, AEStronglyMeasurable (g 0 θ) segMeasure)
    (he : ∀ θ, f 0 θ = ∫ x, g 0 θ x ∂segMeasure)
    (hb : ∀ j ≤ L, ∃ C : ℝ, ∀ x ∈ Icc (0:ℝ) 1, ∀ θ, ‖g j θ x‖ ≤ C)
    (hf : ∀ j < L, ∀ θ, HasDerivAt (f j) (f (j+1) θ) θ)
    (hg : ∀ j < L, ∀ x ∈ Icc (0:ℝ) 1, ∀ θ,
      HasDerivAt (fun s => g j s x) (g (j+1) θ x) θ)
    (q : ℕ) (hq : q ≤ L) (θ : ℝ) :
    Integrable (g q θ) segMeasure ∧ f q θ = ∫ x, g q θ x ∂segMeasure := by
  induction q generalizing θ with
  | zero =>
    obtain ⟨C,hc⟩ := hb 0 (by omega)
    exact ⟨segment_integrable (hm θ) (fun x hx => hc x hx θ),he θ⟩
  | succ q ih =>
    have hq' : q < L := by omega
    have hm' (s : ℝ) := (ih hq'.le s).1.aestronglyMeasurable
    obtain ⟨C,hc⟩ := hb (q+1) hq
    have hm'' := segment_meas hm' (hg q hq') θ
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F:=g q) (F':=g (q+1)) (x₀:=θ) (μ:=segMeasure)
      (bound:=fun _ => C) univ_mem (Eventually.of_forall hm')
      (ih hq'.le θ).1 hm'' (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact fun s _ => hc x (Ioc_subset_Icc_self hx) s)
      (integrable_const C) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact fun s _ => hg q hq' x (Ioc_subset_Icc_self hx) s)
    have h := hf q hq' θ
    rw [show f q = _ from funext fun s => (ih hq'.le s).2] at h
    exact ⟨hd.1,h.unique hd.2⟩

#print axioms segment_integrable
#print axioms segment_norm
#print axioms segment_meas
#print axioms segment_stack
end Helmholtz.P1S5Cone
end
