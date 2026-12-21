import GeRigidIncoming

/-!
Lemma 5.3, lines 1568–1571. Classification C.
Continuity up to grazing follows from the incoming angle computed
on the initial Euclidean collar. No derivative at a coincident pair
is needed for an individual travel time.
-/

noncomputable section
namespace Helmholtz.Simple.Rigidity
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real

variable {n : Index} {b s u : ℝ}

theorem incidence_at_touch (hb : 1 < b) (hn : CollarMedium b n)
    (hu : u ∈ Icc (0:ℝ) (circulation b))
    (he : boundaryPoint b (s+u) = boundaryPoint b s) :
    ContinuousWithinAt (incidence b n s) (Icc 0 (circulation b)) u := by
  obtain ⟨ρ,hρ,hf⟩ := free_entry hb hn
  have hp := zero_lt_one.trans hb
  have hc : Continuous (fun v ↦ ‖boundaryPoint b (s+v)-boundaryPoint b s‖) :=
    (((boundary_continuous b).comp (continuous_const.add continuous_id)).sub
      continuous_const).norm
  have hh : ‖boundaryPoint b (s+u)-boundaryPoint b s‖ < ρ := by simpa [he] using hρ
  have ht (v : ℝ) (hv : v ∈ Icc (0:ℝ) (circulation b))
      (hs : ‖boundaryPoint b (s+v)-boundaryPoint b s‖ < ρ) :
      incidence b n s v = Real.cos (v/(2*b)) := by
    rcases hv.1.eq_or_lt with h|h
    · rw [← h,incidence_zero,zero_div,Real.cos_zero]
    rcases hv.2.eq_or_lt with h'|h'
    · have hr : circulation b/(2*b) = π := by unfold circulation; field_simp
      rw [h',incidence_end hp,hr,Real.cos_pi]
    exact hf s v ⟨h,h'⟩ hs
  have hd : u ∈ Icc (0:ℝ) (circulation b) → incidence b n s u = Real.cos (u/(2*b)) :=
    fun hu ↦ ht u hu hh
  have hm : Continuous (fun v ↦ Real.cos (v/(2*b))) := by fun_prop
  apply hm.continuousWithinAt.congr_of_eventuallyEq _ (hd hu)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((hc.tendsto u).eventually (Iio_mem_nhds hh))]
    with v hv hρ'
  exact ht v hv hρ'

theorem incidence_continuous (hb : 1 < b) (hn : CollarMedium b n)
    (ha : Away b n) (s : ℝ) : ContinuousOn (incidence b n s) (Icc 0 (circulation b)) := by
  intro u hu
  rcases hu.1.eq_or_lt with hs|hs
  · rw [← hs]
    exact incidence_at_touch hb hn (hs.symm ▸ hu) (by simp)
  rcases hu.2.eq_or_lt with ht|ht
  · rw [ht]
    exact incidence_at_touch hb hn (ht ▸ hu) (arc_period (zero_lt_one.trans hb) s)
  exact (incidence_diff (zero_lt_one.trans hb) ha ⟨hs,ht⟩ s).continuousAt.continuousWithinAt

#print axioms incidence_at_touch
#print axioms incidence_continuous
end Helmholtz.Simple.Rigidity
end
