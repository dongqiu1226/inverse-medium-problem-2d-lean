import FinishB2Angular

/-! Compactness is used on a closed inner disk and one closed lap.
The denominator for the two coordinate slopes is the squared length
of a single vector. In particular the same constant works at the seam. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder.Variation
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.Upper.Incoming Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint boundary_continuous)
open Helmholtz.Simple.Rigidity (arcTangent arc_derivative circulation circulation_pos arc_period)
open Helmholtz.P1S5Prior
open Helmholtz.P1S5Polar (Joint)
open Filter Set Metric
open scoped Topology ContDiff
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024

variable {S : Set Medium} {hs : SimpleFamily S} {s : Survey} {R b : ℝ}
  {n : Medium} {p : Face}

theorem col_formula (hb : 1 < b) (hR : b < R) (d : SmoothDisk n R) (hx : ‖p.1‖ < b) :
    col (view b n) p up =
      fderiv ℝ normalize (start b n p)
        (fderiv ℝ (Function.uncurry (velocity n)) (toArc b p) (0,arcTangent b p.2)) := by
  have hv := (d.launch _ (start_open (p:=p) hb hR hx)).differentiableAt (by norm_num)
  have hf := (normalize_diff (start_ne (p:=p) hb (smaller d.simple hb.le hR.le) hx)).differentiableAt
    (by norm_num)
  have hd : HasDerivAt (fun t => toArc b (p.1,t)) (0,arcTangent b p.2) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (arc_derivative (zero_lt_one.trans hb) p.2)
  have hu : HasDerivAt (fun t => view b n (p.1,t)) (col (view b n) p up) p.2 :=
    by
      have hv' := (view_diff (p:=p) hb hR d hx).hasFDerivAt
      exact hv'.comp_hasDerivAt_of_eq p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)) rfl
  have ht := hv.hasFDerivAt.comp_hasDerivAt p.2 hd
  have hfinal := hf.hasFDerivAt.comp_hasDerivAt p.2 ht
  exact hu.unique hfinal

theorem col_period (hb : 1 < b) (hR : b < R) (d : SmoothDisk n R) {x : Plane}
    (hx : ‖x‖ < b) : Function.Periodic
      (fun t => col (view b n) (x,t) up) (circulation b) := by
  have hh (t : ℝ) : HasDerivAt (fun u => view b n (x,u)) (col (view b n) (x,t) up) t :=
    (view_diff (p:=(x,t)) hb hR d hx).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))
  have he : Function.Periodic (fun u => view b n (x,u)) (circulation b) := by
    intro t
    simp only [view,Function.comp_apply,start,arc_period (zero_lt_one.trans hb) t]
  intro t
  dsimp only
  have hh' := (hh (t+circulation b)).comp_add_const t (circulation b)
  exact (hh'.congr_of_eventuallyEq (Eventually.of_forall fun r => (he r).symm)).unique (hh t)

def ColumnJoint (hs : SimpleFamily S) (R : ℝ) :=
  ContinuousOn (fun z : Param S × Joint => velocity (media hs z.1) z.2.1 z.2.2)
    (univ ×ˢ Flow.openPairs R) ∧
  ContinuousOn (fun z : Param S × Joint => fderiv ℝ (Function.uncurry (velocity (media hs z.1))) z.2)
    (univ ×ˢ Flow.openPairs R)

def columnSet (s : Survey) := closedBall (0:Plane) s.D ×ˢ Icc 0 (circulation s.b)

theorem col_joint (h : RegularPolar hs R) (hne : S.Nonempty) (hr : s.b < R)
    (hj : ColumnJoint hs R) :
    ContinuousOn (fun z : Param S × Face => col (view s.b (media hs z.1)) z.2 up)
      (univ ×ˢ columnSet s) := by
  let K := (univ : Set (Param S)) ×ˢ columnSet s
  let u := fun z : Param S × Face => (z.1,toArc s.b z.2)
  have hp := s.hd.trans s.hb
  have hx (z : Param S × Face) (hz : z ∈ K) : ‖z.2.1‖ < s.b :=
    (mem_closedBall_zero_iff.mp hz.2.1).trans_lt s.hb
  have hu : Continuous u := continuous_fst.prodMk
    (continuous_snd.fst.prodMk ((boundary_continuous _).comp continuous_snd.snd))
  have hm : MapsTo u K (univ ×ˢ Flow.openPairs R) :=
    fun z hz => ⟨mem_univ _,start_open (p:=z.2) hp hr (hx z hz)⟩
  have hs' : ContinuousOn (fun z => start s.b (media hs z.1) z.2) K :=
    hj.1.comp hu.continuousOn hm
  have hf : ContinuousOn (fun z => fderiv ℝ normalize (start s.b (media hs z.1) z.2)) K := by
    intro z hz
    exact ((normalize_diff (start_ne (p:=z.2) hp (smaller (h.simple z.1) hp.le hr.le)
      (hx z hz))).continuousAt_fderiv (by norm_num)).comp_continuousWithinAt
        (f:=fun w : Param S × Face => start s.b (media hs w.1) w.2) (hs' z hz)
  have ht : Continuous (arcTangent s.b) := by unfold arcTangent; fun_prop
  have ha : Continuous (fun z : Param S × Face => ((0:Plane),arcTangent s.b z.2.2)) :=
    continuous_const.prodMk (ht.comp continuous_snd.snd)
  have hcol := hf.clm_apply ((hj.2.comp hu.continuousOn hm).clm_apply ha.continuousOn)
  refine hcol.congr ?_
  exact fun z hz => col_formula (p:=z.2) hp hr (smooth_disk hs hne z.1 (h.simple z.1)) (hx z hz)

theorem col_floor (h : RegularPolar hs R) (hne : S.Nonempty) (hr : s.b < R)
    (hj : ColumnJoint hs R) :
    ∃ d : ℝ, 0 < d ∧ ∀ n ∈ S, ∀ p ∈ Boundary.interior s.D, d ≤ ‖col (view s.b n) p up‖ := by
  letI : CompactSpace (Param S) := isCompact_iff_compactSpace.mp (compact_family hs)
  let K := (univ : Set (Param S)) ×ˢ columnSet s
  let g := fun z : Param S × Face => ‖col (view s.b (media hs z.1)) z.2 up‖
  have hk : IsCompact K := isCompact_univ.prod ((isCompact_closedBall _ _).prod isCompact_Icc)
  have hp := s.hd.trans s.hb
  have hL := circulation_pos (zero_lt_one.trans hp)
  obtain ⟨n,hn⟩ := id hne
  obtain ⟨w,_⟩ := covers hs hn
  have hn' : K.Nonempty :=
    ⟨(w,0,0),mem_univ _,mem_closedBall_self (zero_lt_one.trans s.hd).le,left_mem_Icc.mpr hL.le⟩
  have hc : ContinuousOn g K := (col_joint h hne hr hj).norm
  obtain ⟨z,hz,hz'⟩ := hk.exists_isMinOn hn' hc
  have hx := (mem_closedBall_zero_iff.mp hz.2.1).trans_lt s.hb
  have hne' := transverse_view hs hne z.1 hp hr (h.simple z.1) hx z.2.2
  have hpos := norm_pos_iff.mpr hne'
  refine ⟨g z,hpos,?_⟩
  rintro a ha ⟨x,t⟩ hxt
  obtain ⟨k,rfl⟩ := covers hs ha
  obtain ⟨u,hu,m,rfl⟩ := HalfOrder.wrap hL t
  have hx' : ‖x‖ < s.D := hxt
  have hper := col_period hp hr (smooth_disk hs hne k (h.simple k)) (hx'.trans s.hb)
  have hmin : g z ≤ g (k,x,u) := hz' (show (k,x,u) ∈ K from
    ⟨mem_univ _,mem_closedBall_zero_iff.mpr hx'.le,hu⟩)
  have he : col (view s.b (media hs k)) (x,u + m • circulation s.b) up =
      col (view s.b (media hs k)) (x,u) up := hper.zsmul m u
  rw [he]
  exact hmin

end Helmholtz.Simple.Upper.HalfOrder.Variation
end
