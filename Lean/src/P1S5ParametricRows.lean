import P1S5CylinderBounds

/-!
Class C. Lemma 5.5, source/main.tex 1678–1684.
Joint continuity in the endpoints and perturbation parameter gives
strong convergence in the exact boundary L² space.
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

theorem parameter_rows {A : ArcPair × ℝ → ℝ} (ha : Continuous A) (V : ℝ → OutData b)
    (hv : ∀ t, ∀ᵐ z ∂boundaryMeasure b, V t z = A (z,t)) :
    ContinuousAt V 0 := by
  let G := fun p : ArcPair × ℝ => (A p - A (p.1,0)) ^ 2
  have hg : Continuous G := (ha.sub (ha.comp (continuous_fst.prodMk continuous_const))).pow 2
  have he (t : ℝ) : (∫ z, G (z,t) ∂boundaryMeasure b) = ‖V t - V 0‖^2 := by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (V t) (V 0),hv t,hv 0] with z hz ht h₀
    simp only [G,pow_two,Real.inner_apply,hz,Pi.sub_apply,ht,h₀]
  let L := 2*Real.pi*b
  let : IsFiniteMeasure (boundaryMeasure b) := boundary_finite b
  have hk := ((isCompact_Icc (a:=0) (b:=L)).prod (isCompact_Icc (a:=0) (b:=L))).prod
    (isCompact_closedBall (0:ℝ) 1)
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hg.continuousOn
  have hc : ContinuousAt (fun t => ∫ z, G (z,t) ∂boundaryMeasure b) 0 := by
    apply continuousAt_of_dominated (bound:=fun _ => C)
    · exact Eventually.of_forall fun t =>
        (hg.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    · filter_upwards [closedBall_mem_nhds (0:ℝ) zero_lt_one] with t ht
      filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)] with z hz
      exact hC (z,t) ⟨⟨Ico_subset_Icc_self hz.1,Ico_subset_Icc_self hz.2⟩,ht⟩
    · exact integrable_const C
    exact Eventually.of_forall fun z =>
      (hg.comp (continuous_const.prodMk continuous_id)).continuousAt
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  simpa only [he,Real.sqrt_sq (norm_nonneg _),sub_self,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),Real.sqrt_zero] using hc.tendsto.sqrt

def secantData (b : ℝ) (h : ContDiff ℝ 1 F) (t : ℝ) : OutData b :=
  (row_mem (g:=fun z => dArc F (z,t))
    ((arc_cont h).comp (continuous_id.prodMk continuous_const)) b).toLp _

theorem secant_ae (b : ℝ) (h : ContDiff ℝ 1 F) (t : ℝ) :
    ∀ᵐ z ∂boundaryMeasure b, secantData b h t z = dArc F (z,t) :=
  (row_mem (g:=fun z => dArc F (z,t))
    ((arc_cont h).comp (continuous_id.prodMk continuous_const)) b).coeFn_toLp

theorem secant_cont (b : ℝ) (h : ContDiff ℝ 1 F) :
    ContinuousAt (secantData b h) 0 :=
  parameter_rows (arc_cont h) _ (secant_ae b h)

#print axioms parameter_rows
#print axioms secant_ae
#print axioms secant_cont
end Helmholtz.Interfaces.RayForms
end
