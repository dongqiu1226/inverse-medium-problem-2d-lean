import NextB1Formulas

/-! §5.5. Apply the three classical formulas to one and the same
incoming flow. In particular, the density in the polar normal kernel
and the one transported by the Liouville map are not independent. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Prior
open scoped Topology Real ContDiff ENNReal
set_option maxHeartbeats 3000000

variable {S : Set Medium} {n : Medium} {b R : ℝ} {s : Survey} {x : Plane}

theorem entry_state (hb : 1 < b) (hd : SimpleDisc n b) (hx : ‖x‖ < b) (θ : ℝ) :
    entryAt b n x θ ∈ incomingWindow b ∧
    centerAt b n x θ ∈ Ioo 0 (actualExit b n (entryAt b n x θ)) ∧
    actualFlow b n (entryAt b n x θ) (centerAt b n x θ) = (x,opticalV n x θ) := by
  have hh := orientedShot hb hd hx false θ
  have hv := orientedV_unit n x false θ
  rw [entryAt_val hx,centerAt_val hx]
  refine ⟨(hh.launch hv).1,⟨hh.hit.1,?_⟩,?_⟩
  · exact (lt_add_of_pos_right _ hh.negate.hit.1).trans_eq (hh.total hv).symm
  simpa [orientedV] using hh.relaunch_state hv

theorem actual_liouville (H : SantaloIdentity) (hs : SimpleFamily S)
    (hne : S.Nonempty) (a : Param S) (hb : 1 < b) (hR : b < R)
    (hd : SimpleDisc (media hs a) R) :
    FullLiouville (media hs a) b (actualFlow b) (actualExit b) (entryAt b (media hs a)) := by
  have h := smooth_disk hs hne a hd
  have hb' := smaller hd hb.le hR.le
  have hdom := h.measurable_domain hb hR
  have hm := measurable_flight hs hne a hb hb'
  obtain ⟨hq,hp⟩ := h.entry_measurable hb hR (continuous_interior_map hs hne a false)
  exact ⟨hdom,hm,hq.prodMk measurable_fst,
    H _ _ hb hb' (media_spec hs a).2.2.1 _ _ _ (centerAt b (media hs a))
      (fun q hq => all_flights hb hb' _ hq.2) (fun _ hx => entry_state hb hb' hx)
      hdom hm hq hp⟩

private theorem fan_measurable (hb : 1 < b) (hd : SimpleDisc n b)
    (hx : ‖x‖ < b) (e : Bool) (hc : Continuous (Function.uncurry (interiorMap n e))) :
    Measurable (fun θ : ℝ => rest b n e (x,θ)) ∧
    Measurable (fun p : Fan => interiorMap n e (x,p.1) p.2) := by
  have hc₁ : Continuous (fun θ : ℝ => (x,θ)) := continuous_const.prodMk continuous_id
  have hc₂ : Continuous (fun p : Fan => ((x,p.1),p.2)) :=
    (continuous_const.prodMk continuous_fst).prodMk continuous_snd
  exact ⟨((rest_cont hb hd hc).comp_continuous hc₁ (fun _ => hx)).measurable,
    (hc.comp hc₂).measurable⟩

private theorem fan_coarea {Z : ℝ → ℝ → Plane × Plane} {d : ℝ → ℝ} {j : Plane → ℝ}
    (ht : Measurable d) (hg : Measurable (fun p : Fan => (Z p.1 p.2).1))
    (hj : Measurable j)
    (hp : ∀ p : Fan, p.2 ∈ Ioc 0 (d p.1) → 0 < j (Z p.1 p.2).1)
    (hc : Measure.map (fun p : Fan => (Z p.1 p.2).1)
      ((rayVolume.restrict (raysTo d)).withDensity (fun p =>
        ENNReal.ofReal (j (Z p.1 p.2).1 / n.n (Z p.1 p.2).1))) = diskArea b) :
    Coarea b n (fun p : Fan => (Z p.1 p.2).1) d j := by
  refine ⟨ht,hg,hj,?_,hc⟩
  exact (ae_restrict_mem (μ := rayVolume) (domain_measurable ht)).mono hp

private theorem fan_positive (hb : 1 < b) (hR : b < R)
    (hd : SimpleDisc n b) (hf : Jets.Unfocal n R) (hx : ‖x‖ < b)
    (e : Bool) (p : Fan) (hp : p.2 ∈ Ioc 0 (rest b n e (x,p.1))) :
    0 < localJ R n x (interiorMap n e (x,p.1) p.2) := by
  have hu := orientedShot hb hd hx e p.1
  have hy := hu.segment_le (t:=p.2) hp
  have he := hu.nonconstant (t:=p.2) hp.1 hy
  exact (hf _ _ (hx.trans hR).le (hy.trans hR.le) he).trans_eq
    (localJ_eq (n := n) (hx.trans hR) (hy.trans_lt hR) he).symm

private theorem jac_slice {j : Plane → Plane → ℝ}
    (hm : Measurable (Function.uncurry j)) (x : Plane) : Measurable (j x) :=
  hm.comp (show Measurable (fun y : Plane => (x,y)) from measurable_const.prodMk measurable_id)

theorem actual_fan (H : PolarJacobiFormula) (hb : 1 < b) (hR : b < R)
    (hd : SimpleDisc n b) (hn : ContDiff ℝ 4 n.n) (hf : Jets.Unfocal n R)
    (hm : Measurable (Function.uncurry (localJ R n))) (hx : ‖x‖ < b)
    (e : Bool) (hc : Continuous (Function.uncurry (interiorMap n e))) :
    Coarea b n (fun p : Fan => interiorMap n e (x,p.1) p.2)
      (fun θ => rest b n e (x,θ)) (localJ R n x) := by
  let Z := fun θ => traceRay n x (orientedV n x e θ)
  let d := fun θ => rest b n e (x,θ)
  have hm' := fan_measurable hb hd hx e hc
  have ht := hm'.1
  have hg := hm'.2
  have hj := jac_slice (j := localJ R n) hm x
  have hu := orientedShot hb hd hx e
  have hgeo : Measurable (fun p : Fan => (Z p.1 p.2).1) := by
    simpa only [interiorMap,Z] using hg
  have hpos := fan_positive hb hR hd hf hx e
  simp only [interiorMap] at hpos ⊢
  have hcross (θ : ℝ) : 0 < d θ ∧ ‖(Z θ (d θ)).1‖ = b ∧
      ∀ u ∈ Ioo 0 (d θ), ‖(Z θ u).1‖ < b := by
    dsimp only [Z,d,rest]
    exact ⟨(hu θ).hit.1,(hu θ).hit.2,fun u h => (hu θ).before (t:=u) h.1 h.2⟩
  have hc' := H n b hb hd hn x hx e Z d (localJ R n x) (fun θ => (hu θ).sol)
    hcross ht hgeo hj (fun θ t h => (hu θ).fieldAt (t:=t) hn (orientedV_unit n x e θ) hR h)
  exact fan_coarea (n:=n) (b:=b) (Z:=Z) (d:=d) (j:=localJ R n x) ht hgeo hj hpos hc'

structure Aligned (s : Survey) (R : ℝ) : Prop where
  radius : s.b < R
  jacobi : s.j = localJ R
  entry : s.entry = entryAt s.b
  center : s.center = centerAt s.b

variable {hs : SimpleFamily S}

theorem RegularPolar.fan (h : RegularPolar hs R) (H : PolarJacobiFormula)
    (H' : SantaloIdentity) (hne : S.Nonempty) (ha : Aligned s R)
    (a : Param S) : PolarInput s (media hs a) := by
  letI : MetricSpace (Param S) := TopologicalSpace.metrizableSpaceMetric _
  letI : CompactSpace (Param S) := isCompact_iff_compactSpace.mp (compact_family hs)
  have hb := s.hd.trans s.hb
  have hd := fun k => smaller (h.simple k) hb.le ha.radius.le
  have hu : OpticalRays (range (media hs)) s.b (actualFlow s.b) (actualExit s.b) := by
    apply physical_flow hb
    rintro _ ⟨k,rfl⟩
    exact hd k
  obtain ⟨T,_,ht⟩ := uniform_time hs hne hu
  refine ⟨?_,⟨T,ht a⟩,?_,?_⟩
  · rw [ha.entry]
    exact actual_liouville H' hs hne a hb ha.radius (h.simple a)
  · rw [ha.entry,ha.center]
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact Eventually.of_forall fun θ =>
      Ioo_subset_Icc_self (entry_state hb (hd a) (mem_ball_zero_iff.mp hx) θ).2.1
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx e
  have hx' := mem_ball_zero_iff.mp hx
  have hY : fanMap s (media hs a) x e = fun p : Fan =>
      interiorMap (media hs a) e (x,p.1) p.2 := by
    funext p
    rw [fanMap,ha.entry,ha.center]
    exact actual_position hb (hd a) hx' e p.1 p.2
  have hd' : fanDuration s (media hs a) x e = fun θ => rest s.b (media hs a) e (x,θ) := by
    funext θ
    rw [fanDuration,ha.entry,ha.center]
    exact actual_duration hb (hd a) hx' e θ
  rw [hY,hd',ha.jacobi]
  exact actual_fan H hb ha.radius (hd a) (media_spec hs a).2.2.1 (h.unfocal a)
    (h.jets.measurableJ h.simple (fun k => (media_spec hs k).2.2.1) h.unfocal a)
    hx' e (continuous_interior_map hs hne a e)

theorem polar_regular (H : JacobiSignFormula) (hs : SimpleFamily S) (hR : 1 < R)
    (hd : ∀ a, SimpleDisc (media hs a) R)
    (hj : @Jets.PolarJets (Param S) (TopologicalSpace.metrizableSpaceMetric _) (media hs) R) :
    RegularPolar hs R :=
  ⟨hd,fun a => unfocal_of_sign H hR (hd a) (media_spec hs a).2.2.1,hj⟩

#print axioms actual_liouville
#print axioms actual_fan
#print axioms RegularPolar.fan
end Helmholtz.Simple.Upper.Incoming.Boundary
end
