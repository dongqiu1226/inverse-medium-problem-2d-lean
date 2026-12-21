import NextB1Lap

/-! The actual exit lift at grazing need not be assigned a
measurable extension a priori. Inversion on the open momentum
interval gives joint continuity by order bounds at each interior point. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint)
open Helmholtz.Simple.Rigidity (circulation Traces momentum Away incidence time entryRate
  incidence_open arc_period arc_distinct Lens rate_regular)
open scoped Topology Real ContDiff
set_option maxHeartbeats 2000000

variable {b s t u p : ℝ} {n : Medium} {U : Traces} {q : ArcPair}

theorem incidence_fixed (hb : 0 < b) (ha : Away b n.n)
    (hu : u ∈ Ioo (0:ℝ) (circulation b)) :
    Continuous (fun q : ArcPair => incidence b n.n q.1 u) := by
  refine continuous_iff_continuousAt.mpr ?_
  intro q
  have hc : Continuous (fun y : ArcPair => (y.1,y.1+u)) :=
    continuous_fst.prodMk (continuous_fst.add continuous_const)
  have h := (rate_regular (ha.germ (arc_distinct hb hu q.1))).continuousAt
  simpa only [incidence_open _ hu,Function.comp_def,Function.uncurry,Pi.neg_apply] using!
    (h.comp (f:=fun y : ArcPair => (y.1,y.1+u)) (x:=q) hc.continuousAt).neg

theorem LapChart.straddle (h : LapChart b n U)
    (hp : p ∈ momentum) (hu : u ∈ Ioo (0:ℝ) (circulation b)) :
    (u < U s p ↔ p < incidence b n.n s u) ∧
    (U s p < u ↔ incidence b n.n s u < p) := by
  have he := h.lens.entry h.outer (collar _ _) h.smooth s hp
  have ho := h.lens.reverse_order h.outer (collar _ _) h.smooth s
  have hv := Ioo_subset_Icc_self (h.exit.exit s p hp).1
  have hu' := Ioo_subset_Icc_self hu
  constructor
  · constructor
    · intro h'
      exact he.symm.trans_lt (ho hu' hv h')
    intro h'
    by_contra! ht
    exact h'.not_ge ((ho.antitoneOn hv hu' ht).trans_eq he)
  constructor
  · intro h'
    exact (ho hv hu' h').trans_eq he
  intro h'
  by_contra! ht
  exact h'.not_ge (he.symm.trans_le (ho.antitoneOn hu' hv ht))

theorem LapChart.joint (h : LapChart b n U) (hq : q.2 ∈ momentum) :
    ContinuousAt (Function.uncurry U) q := by
  have hq' : ∀ᶠ r : ArcPair in 𝓝 q, r.2 ∈ momentum :=
    (continuous_snd.tendsto q).eventually (isOpen_Ioo.mem_nhds hq)
  have hu := (h.exit.exit q.1 q.2 hq).1
  apply tendsto_order.mpr
  constructor
  · intro a ha
    change a < U q.1 q.2 at ha
    obtain ⟨v,hv,hv'⟩ := exists_between (max_lt ha hu.1)
    have hm : v ∈ Ioo (0:ℝ) (circulation b) :=
      ⟨(le_max_right _ _).trans_lt hv,hv'.trans hu.2⟩
    have he := (h.straddle hq hm).1.mp hv'
    have hc := incidence_fixed (zero_lt_one.trans h.outer) h.smooth hm
    filter_upwards [hq',(isOpen_lt continuous_snd hc).mem_nhds he] with r hr hr'
    exact ((le_max_left _ _).trans_lt hv).trans ((h.straddle hr hm).1.mpr hr')
  intro a ha
  change U q.1 q.2 < a at ha
  obtain ⟨v,hv,hv'⟩ := exists_between (lt_min ha hu.2)
  have hm : v ∈ Ioo (0:ℝ) (circulation b) :=
    ⟨hu.1.trans hv,hv'.trans_le (min_le_right _ _)⟩
  have he := (h.straddle hq hm).2.mp hv
  have hc := incidence_fixed (zero_lt_one.trans h.outer) h.smooth hm
  filter_upwards [hq',(isOpen_lt hc continuous_snd).mem_nhds he] with r hr hr'
  exact ((h.straddle hr hm).2.mpr hr').trans (hv'.trans_le (min_le_left _ _))

theorem LapChart.measurable (h : LapChart b n U) : Measurable (endpoint b U) := by
  let D : Set ArcPair := {q | q.2 ∈ momentum}
  let f : ArcPair → ℝ := fun q => if q.2 ∈ momentum then U q.1 q.2 else 0
  have hd : IsOpen D := isOpen_Ioo.preimage continuous_snd
  have hf : Measurable f := by
    apply measurable_of_isOpen
    intro A hA
    have ho : IsOpen (Function.uncurry U ⁻¹' A ∩ D) := by
      refine isOpen_iff_mem_nhds.mpr fun q hq => ?_
      exact inter_mem (h.joint hq.2 (hA.mem_nhds hq.1)) (hd.mem_nhds hq.2)
    have he : f ⁻¹' A = (Function.uncurry U ⁻¹' A ∩ D) ∪
        ((fun _ : ArcPair => (0:ℝ)) ⁻¹' A ∩ Dᶜ) := by
      ext q
      by_cases hq : q.2 ∈ momentum <;> simp only [f,D,mem_preimage,mem_union,mem_inter_iff,mem_compl_iff,mem_setOf_eq,hq,Function.uncurry] <;> simp
    rw [he]
    exact ho.measurableSet.union
      ((measurable_const hA.measurableSet).inter hd.measurableSet.compl)
  have hw : Measurable (wrap b) := measurable_id.ite
    (measurableSet_lt measurable_id measurable_const) (measurable_id.sub measurable_const)
  exact measurable_fst.prodMk (hw.comp (measurable_fst.add hf))

#print axioms LapChart.joint
#print axioms LapChart.measurable
end Helmholtz.Simple.Upper.Incoming.Boundary
end
