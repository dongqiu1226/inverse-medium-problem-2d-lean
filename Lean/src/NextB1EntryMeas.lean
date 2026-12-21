import NextB1Line

/-! Measurability of the inverse Liouville coordinates. The cutoff
is made in the open disk, not at the discontinuity of arclength. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Prior
open Helmholtz.Simple.Rigidity (arcTangent)
open scoped Topology Real ContDiff
set_option maxHeartbeats 2500000

abbrev Face := Plane × ℝ

def rest (b : ℝ) (n : Medium) (e : Bool) (p : Face) :=
  exitAt b n p.1 (orientedV n p.1 e p.2)

def interiorMap (n : Medium) (e : Bool) (p : Face) (t : ℝ) :=
  (traceRay n p.1 (orientedV n p.1 e p.2) t).1

theorem interior_open (b : ℝ) : IsOpen (interior b) :=
  isOpen_lt continuous_fst.norm continuous_const

variable {S : Set Medium} {n : Medium} {b R : ℝ}

theorem continuous_interior_map (hs : SimpleFamily S) (hne : S.Nonempty) (a : Param S)
    (e : Bool) : Continuous (Function.uncurry (interiorMap (media hs a) e)) := by
  have hn := (media_spec hs a).2.2.1.continuous
  have hv : Continuous (Function.uncurry (opticalV (media hs a))) := by
    have hr : Continuous (fun p : Face => radial p.2) := by unfold radial; fun_prop
    exact ((hn.comp continuous_fst).sqrt.inv₀
      (fun p => (Real.sqrt_pos.mpr ((media hs a).pos p.1)).ne')).smul hr
  have hc : Continuous (fun p : Face => orientedV (media hs a) p.1 e p.2) := by
    cases e
    · exact hv.neg
    exact hv
  have he : Function.uncurry (interiorMap (media hs a) e) =
      fun p : Face × ℝ => Flow.expMap hs a
        (p.1.1,p.2 • orientedV (media hs a) p.1.1 e p.1.2) := by
    funext p
    rw [Flow.scaled,Function.uncurry,interiorMap,traceRay_unique
      (media_spec hs a).2.1.2.1 (canonical_solution hs a _ _)]
  rw [he]
  exact (Flow.exp_three hs hne a).continuous.comp
    (continuous_fst.fst.prodMk (continuous_snd.smul (hc.comp continuous_fst)))

theorem rest_cont (hb : 1 < b) (hd : SimpleDisc n b) {e : Bool}
    (hc : Continuous (Function.uncurry (interiorMap n e))) :
    ContinuousOn (rest b n e) (interior b) := by
  have hq (p : Face) (hp : p ∈ interior b) : InteriorShot b n p.1 (orientedV n p.1 e p.2) :=
    orientedShot hb hd hp e p.2
  have ht (u : ℝ) : Continuous (fun p : Face => ‖interiorMap n e p u‖) :=
    (hc.comp (continuous_id.prodMk continuous_const)).norm
  intro p hp
  apply tendsto_order.mpr
  constructor
  · intro r hr
    obtain ⟨u,hu,hu'⟩ := exists_between (max_lt hr (hq p hp).hit.1)
    have hpos := (le_max_right _ _).trans_lt hu
    have hh : ‖interiorMap n e p u‖ < b := (hq p hp).before hpos hu'
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((isOpen_lt (ht u) continuous_const).mem_nhds hh)]
      with q hq' hd'
    exact ((le_max_left _ _).trans_lt hu).trans (((hq q hq').lt_iff hpos).mpr hd')
  intro r hr
  have hpos := (hq p hp).hit.1.trans hr
  have hh : b < ‖interiorMap n e p r‖ := (hq p hp).after hr
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const (ht r)).mem_nhds hh)]
    with q hq' hd'
  exact ((hq q hq').gt_iff hpos).mpr hd'

theorem SmoothDisk.entry_measurable (h : SmoothDisk n R) (hb : 1 < b) (hR : b < R)
    (hc : Continuous (Function.uncurry (interiorMap n false))) :
    Measurable (Function.uncurry (entryAt b n)) ∧
      Measurable (Function.uncurry (centerAt b n)) := by
  have hd := smaller h.simple hb.le hR.le
  have ht := rest_cont hb hd hc
  let Y := fun p : Face => hitPoint b n p.1 (-opticalV n p.1 p.2)
  let V := fun p : Face => returnV b n p.1 (-opticalV n p.1 p.2)
  have hy : ContinuousOn Y (interior b) :=
    hc.comp_continuousOn (continuousOn_id.prodMk ht)
  have hv : ContinuousOn V (interior b) := by
    intro p hp
    have hh := orientedShot hb hd (x:=p.1) hp false p.2
    have hm : (Y p,p.1) ∈ Flow.openPairs R :=
      ⟨mem_ball_zero_iff.mpr (hh.hit.2.trans_lt hR),mem_ball_zero_iff.mpr (hh.inner.trans hR)⟩
    have hL := (h.launch _ hm).continuousAt
    exact ((ht _ hp).inv₀ hh.hit.1.ne').smul
      (hL.comp_continuousWithinAt (f := fun q : Face => (Y q,q.1)) ((hy.prodMk continuous_fst.continuousOn) _ hp))
  let M := marked b ∘ (interior b).indicator Y
  have hm : Measurable M := (marked_measurable b).comp (cutoff_measurable (interior_open b) hy)
  have ha : Continuous (arcTangent b) := by unfold arcTangent; fun_prop
  have hi : Continuous (fun p : Plane × Plane => inner ℝ p.1 p.2) :=
    continuous_fst.inner (𝕜:=ℝ) continuous_snd
  have hm' := hi.measurable.comp
    ((cutoff_measurable (interior_open b) hv).prodMk (ha.measurable.comp hm))
  refine ⟨?_,cutoff_measurable (interior_open b) ht⟩
  have he : Function.uncurry (entryAt b n) = (interior b).indicator
      (fun p => (M p,inner ℝ ((interior b).indicator V p) (arcTangent b (M p)))) := by
    funext p
    by_cases hp : p ∈ interior b
    · simp only [Function.uncurry,entryAt,indicator_of_mem hp,M,Function.comp_apply,
        Y,V,launchAt]
    simp only [Function.uncurry,entryAt,indicator_of_notMem hp]
  rw [he]
  exact (hm.prodMk hm').indicator (interior_open b).measurableSet

#print axioms rest_cont
#print axioms SmoothDisk.entry_measurable
end Helmholtz.Simple.Upper.Incoming.Boundary
end
