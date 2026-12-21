import Helmholtz.Data

/-! Lemma 4.4, C. Integration over a fixed compact interval preserves
smoothness in a finite-dimensional parameter. All bounds are obtained
on compact neighborhoods of the parameter, before differentiating. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Helmholtz.P1S4Smooth

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set X} {K : Set ℝ} {F : X × ℝ → E} {x : X}

def partialX (F : X × ℝ → E) (p : X × ℝ) : X →L[ℝ] E :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ X ℝ)

theorem partialX_smooth {p : X × ℝ} (h : ContDiffAt ℝ ∞ F p) :
    ContDiffAt ℝ ∞ (partialX F) p := by
  exact (h.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const

theorem partialX_deriv {x : X} {t : ℝ} (h : ContDiffAt ℝ ∞ F (x,t)) :
    HasFDerivAt (fun y => F (y,t)) (partialX F (x,t)) x := by
  exact (h.differentiableAt (by simp)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)

variable [FiniteDimensional ℝ X]

theorem differentiate (hU : IsOpen U) (hK : IsCompact K)
    (h : ∀ x ∈ U, ∀ t ∈ K, ContDiffAt ℝ ∞ F (x,t)) (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ t in K, F (y,t)) (∫ t in K, partialX F (x,t)) x := by
  have hc (y : X) (hy : y ∈ U) : ContinuousOn (fun t => F (y,t)) K :=
    fun t ht => ((h y hy t ht).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hd (y : X) (hy : y ∈ U) (t : ℝ) (ht : t ∈ K) :=
    (partialX_smooth (h y hy t ht)).continuousAt
  have hc' : ContinuousOn (fun t => partialX F (x,t)) K :=
    fun t ht => ((hd x hx t ht).comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨r,hr,hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  have hk := (isCompact_closedBall x r).prod hK
  have hcd : ContinuousOn (partialX F) (Metric.closedBall x r ×ˢ K) :=
    fun p hp => (hd p.1 (hrU hp.1) p.2 hp.2).continuousWithinAt
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hcd
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y t => F (y,t)) (F' := fun y t => partialX F (y,t))
    (bound := fun _ => C) (Metric.closedBall_mem_nhds x hr) ?_
    ((hc x hx).integrableOn_compact hK) (hc'.integrableOn_compact hK).aestronglyMeasurable
    ?_ (integrableOn_const hK.measure_lt_top.ne) ?_
  · filter_upwards [hU.mem_nhds hx] with y hy
    exact ((hc y hy).integrableOn_compact hK).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hK.measurableSet] with t ht y hy
    exact hC (y,t) ⟨hy,ht⟩
  · filter_upwards [ae_restrict_mem hK.measurableSet] with t ht y hy
    exact partialX_deriv (h y (hrU hy) t ht)

theorem smooth (hU : IsOpen U) (hK : IsCompact K)
    (h : ∀ x ∈ U, ∀ t ∈ K, ContDiffAt ℝ ∞ F (x,t)) (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (fun y => ∫ t in K, F (y,t)) x := by
  rw [contDiffAt_infty]
  intro j
  induction j generalizing E with
  | zero =>
    rw [Nat.cast_zero,contDiffAt_zero]
    exact ⟨U,hU.mem_nhds hx,fun _ hy =>
      (differentiate hU hK h hy).continuousAt.continuousWithinAt⟩
  | succ j ih =>
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    exact ⟨fun y => ∫ t in K, partialX F (y,t),
      ⟨U,hU.mem_nhds hx,fun _ hy => differentiate hU hK h hy⟩,
      ih (F := partialX F) (fun y hy t ht => partialX_smooth (h y hy t ht))⟩

#print axioms partialX_smooth
#print axioms partialX_deriv
#print axioms differentiate
#print axioms smooth
end Helmholtz.P1S4Smooth
end
