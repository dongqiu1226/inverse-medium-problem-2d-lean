import FinishB1Single

/-! Santaló on a single possibly perturbed disk. Bound the first-exit
time by the supremum of the continuous chord clock on its closed
parameter square. No uniform escape theorem for the perturbation family
is needed for this application. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
open Set Filter Metric MeasureTheory
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.Rigidity (momentum)
open scoped Topology ContDiff Real
set_option maxHeartbeats 2700000
set_option synthInstance.maxSize 512

variable {n : Medium} {r R : ℝ}

theorem flight_measurable (hd : SimpleDisc n r) (hn : ContDiff ℝ 4 n.n) (hr : 1 < r) :
    Measurable (flightMap n (actualFlow r)) := by
  let U : Set (ArcPair × ℝ) := {z | z.1.2 ∈ momentum}
  let G := fun z : ArcPair × ℝ => (r • radial (z.1.1/r),z.2 • entryVelocity r z.1)
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_fst.snd
  have hg : Continuous G := by unfold G entryVelocity radial; fun_prop
  have he : (fun z : ArcPair × ℝ => (actualFlow r n z.1 z.2).1) =
      U.indicator (shoot n ∘ G) := by
    funext z
    by_cases hz : z ∈ U
    · rw [indicator_of_mem hz,Function.comp_apply]
      dsimp only [G]
      have hf : flight n r z.1 := all_flights hr hd _ hz
      rw [shoot_rescale hd,traceRay_unique hd.2.1 hf.start]
    rw [indicator_of_notMem hz,actualFlow,outside_strip hr hd.2.1 hz] <;> rfl
  have hm : Measurable (fun z : ArcPair × ℝ => (actualFlow r n z.1 z.2).1) := by
    rw [he]
    exact (((shoot_smooth hd hn).continuous.comp hg).measurable.indicator hU.measurableSet)
  exact measurable_fst.prodMk hm

theorem interior_cont (hd : SimpleDisc n R) (hn : ContDiff ℝ 4 n.n) (e : Bool) :
    Continuous (Function.uncurry (interiorMap n e)) := by
  have hv : Continuous (Function.uncurry (opticalV n)) := by
    have hr : Continuous (fun p : Face => radial p.2) := by unfold radial; fun_prop
    exact ((hn.continuous.comp continuous_fst).sqrt.inv₀
      (fun p => (Real.sqrt_pos.mpr (n.pos p.1)).ne')).smul hr
  have hc : Continuous (fun p : Face => orientedV n p.1 e p.2) := by
    cases e
    · exact hv.neg
    exact hv
  have he : Function.uncurry (interiorMap n e) =
      fun p : Face × ℝ => shoot n (p.1.1,p.2 • orientedV n p.1.1 e p.1.2) := by
    funext p
    exact (shoot_rescale hd _ _ _).symm
  rw [he]
  exact (shoot_smooth hd hn).continuous.comp
    (continuous_fst.fst.prodMk (continuous_snd.smul (hc.comp continuous_fst)))

theorem change_of_measure (H : SantaloIdentity) (hd : SimpleDisc n R)
    (hn : ContDiff ℝ 4 n.n) (hr : 1 < r) (hR : r < R) :
    FullLiouville n r (actualFlow r) (actualExit r) (entryAt r n) := by
  have d := smooth hd hn
  have h := smaller hd hr.le hR.le
  have hdom := d.measurable_domain hr hR
  have hm := flight_measurable h hn hr
  obtain ⟨hq,hp⟩ := d.entry_measurable hr hR (interior_cont hd hn false)
  exact ⟨hdom,hm,hq.prodMk measurable_fst,
    H n r hr h hn _ _ _ (centerAt r n) (fun q hq => all_flights hr h _ hq.2)
      (fun _ hx => entry_state hr h hx) hdom hm hq hp⟩

theorem exit_bounded (d : SmoothDisk n R) (hr : 1 < r) (hR : r < R) :
    ∃ T : ℝ, ∀ᵐ q ∂incomingMeasure r, actualExit r n q ≤ T := by
  have cy := d.chart hr hR
  have h := d.actual hr hR
  obtain ⟨T,ht⟩ := (compact_box r).exists_bound_of_continuousOn
    (d.launch_three hr hR).continuous.continuousOn
  refine ⟨T,?_⟩
  filter_upwards [ae_window r] with q hq
  exact (h.same cy.simple hq (cy.hits hq)).2.symm.trans_le (ht _ (endpoint_mem cy hq))

theorem geometry (H : SantaloIdentity) (hd : SimpleDisc n R)
    (hn : ContDiff ℝ 4 n.n) (hr : 1 < r) (hR : r < R) :
    BoundaryGeometry r n (arcs r n) (rate r n) ∧ BoundaryODE r n (arcs r n) := by
  have d := smooth hd hn
  obtain ⟨T,ht⟩ := exit_bounded d hr hR
  have hi := ((change_of_measure H hd hn hr hR).bounded ht).area
  have h := d.actual hr hR
  exact ⟨h.geometry_of_area (d.chart hr hR) (Pencil.lap hd hn hr hR) (d.travel hr hR) hi,h.orbit⟩

#print axioms geometry
end Helmholtz.Simple.Upper.Incoming.Boundary.Pencil
end
