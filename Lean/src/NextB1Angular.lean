import NextB1LapMeas

/-! Starting from d²τ/dsdt, derive the angular substitution in
the arclength square. The deleted point depends on the first variable;
the scalar change of variables is made before applying Fubini. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint)
open Helmholtz.Simple.Rigidity (circulation Traces momentum Away incidence time entryRate
  incidence_open arc_period arc_distinct Lens rate_regular disk_symmetric)
open scoped Topology Real ContDiff ENNReal
set_option maxHeartbeats 2300000

variable {b s t u p : ℝ} {n : Medium} {U ρ : Traces}

structure LapRate (b : ℝ) (n : Medium) (ρ : Traces) : Prop where
  incoming : OpticalComparison.Incoming b (time b n.n) ρ
  strict : ∀ s t, boundaryPoint b s ≠ boundaryPoint b t → 0 < ρ s t

theorem LapRate.derivative (h : LapRate b n ρ)
    (he : boundaryPoint b s ≠ boundaryPoint b t) :
    HasDerivAt (parameter b n s) (-ρ s t) t := by
  have h' := (h.incoming.2.2.2 s t (by simpa only [arc_point] using he)).2.neg
  have hh (t : ℝ) : time b n.n t = fun u => time b n.n u t :=
    funext fun _ => disk_symmetric _ _ _ _
  have hfun : parameter b n s = fun t => -deriv (time b n.n t) s := by
    funext t
    rw [hh t]
    rfl
  rw [hfun]
  exact h'

theorem lap_measure (s b : ℝ) :
    volume.restrict (others b s) = volume.restrict (lap b) := by
  apply Measure.restrict_congr_set
  filter_upwards [show ∀ᵐ t : ℝ, t ≠ s from ae_iff.mpr (by simp)] with t ht
  apply propext
  change t ∈ lap b \ {s} ↔ t ∈ lap b
  simp [ht]

theorem LapChart.row (h : LapChart b n U) (r : LapRate b n ρ) (hs : s ∈ lap b)
    (F : ArcPair → ℝ) :
    (∫ p in momentum, F (endpoint b U (s,p))) =
    ∫ t in lap b, ρ s t * F (s,t) := by
  have hd (t : ℝ) (ht : t ∈ others b s) :
      HasDerivWithinAt (parameter b n s) (-ρ s t) (others b s) t :=
    (r.derivative (separated (zero_lt_one.trans h.outer) hs ht)).hasDerivWithinAt
  have hm : MeasurableSet (others b s) :=
    measurableSet_Ico.diff (measurableSet_singleton s)
  have hj := h.bij hs
  have hv := integral_image_eq_integral_abs_deriv_smul hm hd hj.injOn
    (fun p => F (endpoint b U (s,p)))
  rw [hj.image_eq] at hv
  rw [hv,← lap_measure s b]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hm] with t ht
  rw [(h.left hs ht).2,abs_neg,abs_of_nonneg (r.incoming.2.1 _ _),smul_eq_mul]

theorem LapChart.change (h : LapChart b n U) (r : LapRate b n ρ) (F : ArcPair → ℝ)
    (hi : Integrable (fun q => F (endpoint b U q)) (incomingMeasure b))
    (hj : Integrable (fun z => ρ z.1 z.2 * F z) (boundaryMeasure b)) :
    (∫ q, F (endpoint b U q) ∂incomingMeasure b) =
      ∫ z, ρ z.1 z.2 * F z ∂boundaryMeasure b := by
  change (∫ q in lap b ×ˢ momentum, F (endpoint b U q) ∂(volume.prod volume)) =
    ∫ z in lap b ×ˢ lap b, ρ z.1 z.2 * F z ∂(volume.prod volume)
  erw [setIntegral_prod _ hi,setIntegral_prod _ hj]
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ s ∂volume.restrict (lap b), s ∈ lap b from
    ae_restrict_mem measurableSet_Ico] with s hs
  exact h.row r hs F

def boxK (b : ℝ) := Icc 0 (circulation b) ×ˢ Icc 0 (circulation b)
theorem compact_box (b : ℝ) : IsCompact (boxK b) :=
  isCompact_Icc.prod isCompact_Icc

theorem endpoint_mem (h : LapChart b n U) {q : ArcPair} (hq : q ∈ incomingWindow b) :
    endpoint b U q ∈ boxK b :=
  ⟨Ico_subset_Icc_self hq.1,Ico_subset_Icc_self (h.right hq.1 hq.2).1.1⟩

theorem ae_window (b : ℝ) : ∀ᵐ q ∂incomingMeasure b, q ∈ incomingWindow b :=
  ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ioo)

theorem LapChart.continuous_change (h : LapChart b n U)
    (r : LapRate b n ρ) {F : ArcPair → ℝ} (hf : Continuous F) :
    (∫ q, F (endpoint b U q) ∂incomingMeasure b) =
      ∫ z, ρ z.1 z.2 * F z ∂boundaryMeasure b := by
  haveI : IsFiniteMeasure (incomingMeasure b) := finite_incoming b
  apply h.change r F
  · obtain ⟨A,hA⟩ := (compact_box b).exists_bound_of_continuousOn hf.continuousOn
    refine (integrable_const A).mono' (hf.measurable.comp h.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_window b] with q hq
    exact hA _ (endpoint_mem h hq)
  exact (((r.incoming.1.mul hf).continuousOn.integrableOn_compact
    (compact_box b))).mono_set (prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)

#print axioms LapChart.row
#print axioms LapChart.change
#print axioms LapChart.continuous_change
end Helmholtz.Simple.Upper.Incoming.Boundary
end
