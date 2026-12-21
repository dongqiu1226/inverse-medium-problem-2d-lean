import NextB1Atlas

/-! The selectors used by the incoming-space transform are defined on
the full plane. Outside the open momentum strip the initial direction
is tangential. The selected flow vanishes there by uniqueness. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Prior
open Helmholtz.Simple.Rigidity (momentum time arc_distinct)
open scoped Topology Real ContDiff
set_option maxHeartbeats 2400000

variable {S : Set Medium} {n : Medium} {b R : ℝ} {q : ArcPair}

theorem outside_strip (hb : 1 < b) (hn : ContDiff ℝ 2 n.n)
    (hp : q.2 ∉ momentum) : selected n b q = (0,0) := by
  have hsq : 1 - q.2^2 ≤ 0 := by
    by_contra! ht
    apply hp
    constructor <;> nlinarith [sq_nonneg (q.2-1),sq_nonneg (q.2+1)]
  have hx : ‖b • radial (q.1/b)‖ = b := by
    rw [position_eq,PhaseLift.Single.boundary_radius (zero_lt_one.trans hb)]
  have ht : inner ℝ (b • radial (q.1/b)) (entryVelocity b q) = 0 := by
    rw [entryVelocity,Real.sqrt_eq_zero_of_nonpos hsq,zero_smul,sub_zero,
      real_inner_smul_left,real_inner_smul_right,radial_orthogonal,mul_zero,mul_zero]
  obtain ⟨Z,hZ,hd,hout⟩ := tangent_free_line n (hb.trans_eq hx.symm) ht 0
  unfold selected
  apply dif_neg
  rintro ⟨p,hp⟩
  have he := phase_uniqueness hn hp.1.2 hd (hp.1.1.trans hZ.symm)
  have hh := hp.2.2.2.1 (p.2/2) ⟨half_pos hp.2.1,half_lt_self hp.2.1⟩
  rw [he] at hh
  exact hh.not_ge (hx.symm.trans_le (hout _))

theorem SmoothDisk.measurable_exit (h : SmoothDisk n R) (hb : 1 < b) (hR : b < R) :
    Measurable (actualExit b n) := by
  let U := turn b n
  let W : Set ArcPair := {q | q.2 ∈ momentum}
  let φ := fun q : ArcPair => (q.1,q.1+U q.1 q.2)
  have ho : IsOpen W := isOpen_Ioo.preimage continuous_snd
  have he : actualExit b n = W.indicator (Function.uncurry (time b n.n) ∘ φ) := by
    funext q
    by_cases hq : q ∈ W
    · rw [indicator_of_mem hq]
      exact ((h.exit hb hR).exit q.1 q.2 hq).2.2.symm
    rw [indicator_of_notMem hq,actualExit,outside_strip hb h.simple.2.1 hq]
  rw [he]
  apply cutoff_measurable ho
  intro q hq
  have hc : ContinuousAt φ q :=
    continuousAt_fst.prodMk (continuousAt_fst.add ((h.chart hb hR).joint hq))
  have hd := h.off_diagonal hb hR (arc_distinct (zero_lt_one.trans hb)
    (h.turn_open hb hR q.1 hq) q.1)
  exact (hd.continuousAt.comp (f:=φ) (x:=q) hc).continuousWithinAt

theorem SmoothDisk.measurable_domain (h : SmoothDisk n R) (hb : 1 < b) (hR : b < R) :
    MeasurableSet (flightDomain n (actualExit b)) :=
  (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd ((h.measurable_exit hb hR).comp measurable_fst))

theorem measurable_flight (hs : SimpleFamily S) (hne : S.Nonempty) (a : Param S)
    (hb : 1 < b) (hd : SimpleDisc (media hs a) b) :
    Measurable (flightMap (media hs a) (actualFlow b)) := by
  let W : Set (ArcPair × ℝ) := {p | p.1.2 ∈ momentum}
  let G := fun p : ArcPair × ℝ => (b • radial (p.1.1/b), p.2 • entryVelocity b p.1)
  have ho : IsOpen W := isOpen_Ioo.preimage continuous_fst.snd
  have hc : Continuous G := by
    unfold G entryVelocity radial
    fun_prop
  have he : (fun p : ArcPair × ℝ => (actualFlow b (media hs a) p.1 p.2).1) =
      W.indicator (Flow.expMap hs a ∘ G) := by
    funext p
    by_cases hp : p ∈ W
    · rw [indicator_of_mem hp,Function.comp_apply]
      dsimp only [G]
      rw [Flow.scaled]
      have hf : flight (media hs a) b p.1 := all_flights hb hd _ hp
      have hz := canonical_solution hs a (b • radial (p.1.1/b)) (entryVelocity b p.1)
      exact congrArg (fun Z : Orbit => (Z p.2).1)
        (phase_uniqueness hd.2.1 hf.start.2 hz.2 (hf.start.1.trans hz.1.symm))
    rw [indicator_of_notMem hp,actualFlow,outside_strip hb hd.2.1 hp]
    rfl
  have hm : Measurable (fun p : ArcPair × ℝ => (actualFlow b (media hs a) p.1 p.2).1) := by
    rw [he]
    exact (((Flow.exp_three hs hne a).continuous.comp hc).measurable.indicator ho.measurableSet)
  exact measurable_fst.prodMk hm

#print axioms SmoothDisk.measurable_exit
#print axioms measurable_flight
end Helmholtz.Simple.Upper.Incoming.Boundary
end
