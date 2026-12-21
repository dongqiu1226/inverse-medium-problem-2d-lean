import P1S5Cylinder

/-!
Class C. Lemma 5.5, source/main.tex 1678–1684.
Relate position and density on the endpoint cylinder to the
incoming ray and its two Cartesian derivatives.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
set_option maxHeartbeats 1400000
variable {b T : ℝ} {n : Medium} {u : Rays} {τ : ExitTimes}
  {f g : Plane → ℝ} {v : Contrast} {E : EndpointChange b} {F : ArcPair × ℝ → ℝ}
variable {H : Cylinder}

variable {i : Test 1} {q : ArcPair} {t : ℝ}

theorem cylinder_integral {a : ℝ} {g f : ℝ → ℝ} (ha : a ≤ T)
    (hi : IntegrableOn g (Icc 0 T))
    (he : ∀ t ∈ Icc 0 T, g t = (Icc 0 a).indicator f t) :
    IntegrableOn f (Icc 0 a) ∧ (∫ t in Icc 0 T, g t) = ∫ t in Icc 0 a, f t := by
  have he' : g =ᵐ[volume.restrict (Icc 0 T)] (Icc 0 a).indicator f := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact he t ht
  have hi' := (integrable_indicator_iff measurableSet_Icc).mp (hi.congr he')
  rw [IntegrableOn,Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc_right ha)] at hi'
  refine ⟨hi',?_⟩
  rw [integral_congr_ae he',integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc,inter_eq_left.mpr (Icc_subset_Icc_right ha)]

theorem Cylinder.active (H : Cylinder) (E : EndpointChange b)
    (hf : TestSource f i.val) (hp : H.P (E.endpoint q,t) = (u n q t).1)
    (hw : H.W (E.endpoint q,t) = (n.n (u n q t).1)⁻¹) :
    H.integrand f (E.endpoint q,t) = f (u n q t).1 / n.n (u n q t).1 ∧
    dArc (H.integrand f) (E.endpoint q,t) = jacobiIntegrand n u (H.coeffs E n) f q t := by
  refine ⟨by simp [integrand,hp,hw,div_eq_mul_inv,mul_comm],?_⟩
  rw [H.slope hf,source_direction]
  simp [jacobiIntegrand,coeffs,factors,hp]
  field_simp [(n.pos (u n q t).1).ne']
  ring

theorem CylinderChart.values (h : CylinderChart H E n u τ T) (hf : TestSource f i.val) :
    ∀ᵐ q ∂incomingMeasure b, τ n q ≤ T ∧ ∀ t ∈ Icc 0 T,
      H.integrand f (E.endpoint q,t) =
        (Icc 0 (τ n q)).indicator (fun s => f (u n q s).1 / n.n (u n q s).1) t ∧
      dArc (H.integrand f) (E.endpoint q,t) =
        (Icc 0 (τ n q)).indicator (jacobiIntegrand n u (H.coeffs E n) f q) t := by
  filter_upwards [h.flight] with q hq
  refine ⟨hq.1,?_⟩
  intro t ht
  obtain ⟨ha,hs⟩ := hq.2 t ht
  by_cases hτ : t ≤ τ n q
  · have ht' : t ∈ Icc 0 (τ n q) := ⟨ht.1,hτ⟩
    rw [indicator_of_mem ht',indicator_of_mem ht']
    rcases lt_or_ge ‖(u n q t).1‖ 1 with hx|hx
    · obtain ⟨hp,hw⟩ := ha ⟨hτ,hx⟩
      exact H.active E hf hp hw
    obtain ⟨h₀,h₁⟩ := hf.outside hx
    obtain ⟨hg,hd⟩ := H.silent_zero hf (hs (.inr hx))
    simp [hg,hd,jacobiIntegrand,component,h₀,h₁]
  have ht' : t ∉ Icc 0 (τ n q) := fun h => hτ h.2
  rw [indicator_of_notMem ht',indicator_of_notMem ht']
  exact H.silent_zero hf (hs (.inl (lt_of_not_ge hτ)))

#print axioms cylinder_integral
#print axioms Cylinder.active
#print axioms CylinderChart.values
end Helmholtz.Interfaces.RayForms
end
