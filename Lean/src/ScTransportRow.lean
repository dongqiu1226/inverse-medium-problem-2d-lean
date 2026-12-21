import ScInteractionSplit

/-!
Lemma 4.7, lines 1150–1163. Row of a one-sided
propagator after a spatial multiplication. The row is
conjugate to the field. No hypothesis on the existence
of an angular kernel for the composition is required.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open ContinuousLinearMap


def transportRow (K : SpatialKernel) (s : RowFamily) (x : Plane) :=
  ∫ y : Plane, conj (K x y) • s y

variable {K : SpatialKernel} {s : RowFamily}
variable {D L C : ℝ} {J : Op} {Y : Synthesis}

theorem disk_row_l1 (hs : rowControl (diskRow L s) C) :
    Integrable (diskRow L s) := by
  classical
  let U := Metric.closedBall (0:Plane) L
  have hU : IsCompact U := isCompact_closedBall _ _
  have hi : Integrable (U.indicator (fun _ ↦ C)) :=
    (integrable_indicator_iff hU.measurableSet).mpr (continuous_const.continuousOn.integrableOn_compact hU)
  refine hi.mono' hs.1.1 ?_
  filter_upwards with x
  by_cases h : x ∈ U
  · rw [indicator_of_mem h]
    exact hs.2 x
  have h' : ¬‖x‖ ≤ L := by simpa [U,Metric.mem_closedBall] using h
  rw [indicator_of_notMem h,disk_zero h',norm_zero]

theorem transported_bound (hb : ∀ x y, ‖K x y‖ ≤ D) (s : RowFamily)
    (x y : Plane) : ‖conj (K x y) • s y‖ ≤ D*‖s y‖ := by
  rw [norm_smul,Complex.norm_conj]
  exact mul_le_mul_of_nonneg_right (hb x y) (norm_nonneg _)

theorem transported_measurable (hk : Continuous (Function.uncurry K))
    (hs : Integrable s) (x : Plane) :
    AEStronglyMeasurable (fun y : Plane ↦ conj (K x y) • s y) volume := by
  have hc : Continuous (fun y ↦ K x y) := hk.comp (continuous_const.prodMk continuous_id)
  exact (Complex.continuous_conj.comp hc).aestronglyMeasurable.smul hs.aestronglyMeasurable

theorem transport_integrable (hk : Continuous (Function.uncurry K))
    (hb : ∀ x y, ‖K x y‖ ≤ D) (hs : Integrable s) (x : Plane) :
    Integrable (fun y : Plane ↦ conj (K x y) • s y) :=
  (hs.norm.const_mul D).mono' (transported_measurable hk hs x)
    (Eventually.of_forall (transported_bound hb s x))

theorem transport_continuous (hk : Continuous (Function.uncurry K))
    (hb : ∀ x y, ‖K x y‖ ≤ D) (hs : Integrable s) :
    Continuous (transportRow K s) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  unfold ContinuousAt transportRow
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y ↦ D*‖s y‖) (Eventually.of_forall (transported_measurable hk hs))
    (Eventually.of_forall fun z ↦ Eventually.of_forall (transported_bound hb s z))
    (hs.norm.const_mul D) ?_
  filter_upwards with y
  have h : Continuous (fun z ↦ K z y) := hk.comp (continuous_id.prodMk continuous_const)
  exact ((Complex.continuous_conj.comp h).smul continuous_const).continuousAt

theorem transport_disk (hk : Continuous (Function.uncurry K))
    (hb : ∀ x y, ‖K x y‖ ≤ D) (hs : Integrable s) (L : ℝ) :
    boundedRow (diskRow L (transportRow K s)) := by
  have hd := (norm_nonneg _).trans (hb 0 0)
  refine (disk_bounded (C := ∫ y : Plane, D * ‖s y‖) (transport_continuous hk hb hs).aestronglyMeasurable
    (integral_nonneg (fun y ↦ mul_nonneg hd (norm_nonneg (s y))))
    (fun x _ ↦ ?_)).1
  exact (norm_integral_le_integral_norm _).trans (integral_mono
    (transport_integrable hk hb hs x).norm (hs.norm.const_mul D)
    (transported_bound hb s x))


theorem transported_inner (hk : Continuous (Function.uncurry K))
    (hb : ∀ x y, ‖K x y‖ ≤ D) (hs : Integrable s) (x : Plane) (g : CircleL2) :
    inner ℂ g (transportRow K s x) =
      ∫ y : Plane, conj (K x y)*inner ℂ g (s y) := by
  have h := ((innerSL ℂ g).restrictScalars ℝ).integral_comp_comm
    (transport_integrable hk hb hs x)
  symm at h
  change inner ℂ g (transportRow K s x) =
    ∫ y : Plane, inner ℂ g (conj (K x y) • s y) at h
  simpa only [inner_smul_right] using h

theorem transport_matches (hk : Continuous (Function.uncurry K))
    (hb : ∀ x y, ‖K x y‖ ≤ D) (hs : Integrable s)
    (ha : kernelAction J K) (hy : Represents Y s) (L : ℝ) :
    rowMatches L (diskRow L (transportRow K s)) (J.comp Y) := by
  intro g
  filter_upwards [ha (Y g)] with x hx
  intro h
  rw [disk_eval h,← inner_conj_symm,transported_inner hk hb hs,← integral_conj,
    comp_apply,hx.2]
  apply integral_congr_ae
  filter_upwards [hy g] with y he
  rw [map_mul,starRingEnd_self_apply,inner_conj_symm,he]

#print axioms disk_row_l1
#print axioms transported_bound
#print axioms transported_measurable
#print axioms transport_integrable
#print axioms transport_continuous
#print axioms transport_disk
#print axioms transported_inner
#print axioms transport_matches

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
