import NextB1Angular

/-! The inverse endpoint Jacobian need only be bounded for rays
long enough to reach the unit disk. The weight is extended by zero
outside one compact representative square. The *region* is kept
periodic so the cylinder need not vanish at the cut of the lap. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint)
open Helmholtz.Simple.Rigidity (circulation Traces)
open scoped Topology Real ContDiff ENNReal
set_option maxHeartbeats 2600000

variable {b : ℝ} {n : Medium} {U ρ : Traces} {γ : OpticalComparison.Rays}
  {z : ArcPair} {C : ℝ}

def visible (b : ℝ) (γ : OpticalComparison.Rays) : Set ArcPair :=
  {z | b-1 ≤ L γ z}

def active (b : ℝ) (γ : OpticalComparison.Rays) := boxK b ∩ visible b γ

def weight (b : ℝ) (γ : OpticalComparison.Rays) (ρ : Traces) :=
  (active b γ).indicator (fun z => (ρ z.1 z.2)⁻¹)

theorem Tube.closed (h : Tube b n γ) : IsClosed (visible b γ) :=
  isClosed_le continuous_const h.initial.continuous.norm

theorem Tube.compact (h : Tube b n γ) : IsCompact (active b γ) :=
  (compact_box b).inter_right h.closed

theorem Tube.transverse (h : Tube b n γ) (r : LapRate b n ρ) (hz : z ∈ visible b γ) :
    0 < ρ z.1 z.2 := by
  apply r.strict
  intro hd
  have he : OpticalComparison.point b z.1 = OpticalComparison.point b z.2 := by
    simpa only [arc_point] using hd
  have hc : OpticalComparison.Allowed b z.1 z.2 (fun _ => OpticalComparison.point b z.1) :=
    ⟨contDiff_const,rfl,he,fun _ _ => mem_closedBall_zero_iff.mpr (boundary_radius h.radius _).le⟩
  have hl := (h.minimizer z.1 z.2).2 _ hc
  rw [h.length z] at hl
  have h₀ : L γ z ≤ 0 := by simpa [OpticalComparison.length] using hl
  exact (sub_pos.mpr h.radius).not_ge (le_trans hz h₀)

theorem Tube.weight_meas (h : Tube b n γ) (r : LapRate b n ρ) :
    Measurable (weight b γ ρ) :=
  r.incoming.1.measurable.inv.indicator h.compact.measurableSet

theorem Tube.weight_bound (h : Tube b n γ) (r : LapRate b n ρ) :
    ∃ C, 0 < C ∧ ∀ z, 0 ≤ weight b γ ρ z ∧ weight b γ ρ z ≤ C := by
  have hf : ContinuousOn (fun z : ArcPair => (ρ z.1 z.2)⁻¹) (active b γ) :=
    r.incoming.1.continuousOn.inv₀ (fun z hz => (h.transverse r hz.2).ne')
  obtain ⟨A,hA⟩ := h.compact.exists_bound_of_continuousOn hf
  have hp : 0 < |A|+1 := by positivity
  refine ⟨|A|+1,hp,?_⟩
  intro z
  by_cases hz : z ∈ active b γ
  · rw [weight,indicator_of_mem hz]
    refine ⟨(inv_pos.mpr (h.transverse r hz.2)).le,?_⟩
    exact (le_abs_self _).trans ((hA z hz).trans ((le_abs_self A).trans (by linarith)))
  rw [weight,indicator_of_notMem hz]
  exact ⟨le_rfl,hp.le⟩

theorem Tube.cancel (h : Tube b n γ) (r : LapRate b n ρ) (A : Set ArcPair)
    (hz : z ∈ boxK b) :
    ρ z.1 z.2 * A.indicator (weight b γ ρ) z =
      (A ∩ visible b γ).indicator (fun _ => (1:ℝ)) z := by
  by_cases hv : z ∈ visible b γ
  · by_cases ha : z ∈ A
    · rw [indicator_of_mem ha,indicator_of_mem (show z ∈ A ∩ visible b γ from ⟨ha,hv⟩),
        weight,indicator_of_mem (show z ∈ active b γ from ⟨hz,hv⟩),
        mul_inv_cancel₀ (h.transverse r hv).ne']
    simp [ha]
  simp [hv,weight,active]

theorem box_ae (b : ℝ) : ∀ᵐ z ∂boundaryMeasure b, z ∈ boxK b := by
  filter_upwards [show ∀ᵐ z ∂boundaryMeasure b, z ∈ lap b ×ˢ lap b from
    ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)] with z hz
  exact ⟨Ico_subset_Icc_self hz.1,Ico_subset_Icc_self hz.2⟩

theorem Tube.push (h : Tube b n γ) (a : LapChart b n U) (r : LapRate b n ρ) :
    Measure.map (endpoint b U) ((incomingMeasure b).withDensity
      (fun q => ENNReal.ofReal (weight b γ ρ (endpoint b U q)))) =
      (boundaryMeasure b).restrict (visible b γ) := by
  letI : IsFiniteMeasure (incomingMeasure b) := finite_incoming b
  letI : IsFiniteMeasure (boundaryMeasure b) := boundary_finite b
  obtain ⟨C,hC,hbound⟩ := h.weight_bound r
  let E := endpoint b U
  let W := weight b γ ρ
  have hi : Integrable (fun q => W (E q)) (incomingMeasure b) := by
    apply (integrable_const C).mono' ((h.weight_meas r).comp a.measurable).aestronglyMeasurable
    filter_upwards with q
    rw [Function.comp_apply,Real.norm_of_nonneg (hbound _).1]
    exact (hbound _).2
  ext A hA
  let G := A.indicator W
  let J := (A ∩ visible b γ).indicator (fun _ => (1:ℝ))
  have he : (fun q => G (E q)) = (E ⁻¹' A).indicator (fun q => W (E q)) := by
    funext q
    by_cases hq : E q ∈ A <;> simp [G,hq]
  have he' : (fun z => ρ z.1 z.2 * G z) =ᵐ[boundaryMeasure b] J := by
    filter_upwards [box_ae b] with z hz
    exact h.cancel r A hz
  have hm := hA.preimage a.measurable
  have hm' := hA.inter h.closed.measurableSet
  have hj : Integrable J (boundaryMeasure b) := (integrable_const _).indicator hm'
  have hiG : Integrable (fun q => G (E q)) (incomingMeasure b) := by
    rw [he]
    exact hi.indicator hm
  have hch := a.change r G hiG (hj.congr he'.symm)
  change (∫ q, G (E q) ∂incomingMeasure b) = _ at hch
  rw [he,integral_indicator hm,integral_congr_ae he'] at hch
  unfold J at hch
  rw [integral_indicator hm',setIntegral_const,smul_eq_mul,mul_one,measureReal_def] at hch
  rw [Measure.map_apply a.measurable hA,withDensity_apply _ hm,
    ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn
      (Eventually.of_forall (fun q => (hbound (E q)).1)),hch,
    ENNReal.ofReal_toReal (measure_ne_top _ _),Measure.restrict_apply hA]

#print axioms Tube.push
end Helmholtz.Simple.Upper.Incoming.Boundary
end
