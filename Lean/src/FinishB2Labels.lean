import FinishB2Rate

/-! Work with the two actual endpoint representatives of the entry
and exit pair. Their images on the circle, unlike their real-valued
representatives, are continuous across the angular seam. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder.Variation
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.Upper.Incoming Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint boundary_radius boundary_continuous)
open Helmholtz.Simple.Rigidity (circulation arc_period circulation_pos arc_distinct)
open Helmholtz.Simple.OpticalComparison (period)
open Helmholtz.P1S5Prior
open Filter Set Metric
open scoped Topology ContDiff
set_option maxHeartbeats 3000000

variable {s : Survey} {n : Medium} {x : Plane} {R b : ℝ} {S : Set Medium}

theorem centered_unique (hb : 0 < b) {r t : ℝ}
    (ht : t ∈ Icc (r-circulation b/2) (r+circulation b/2))
    (he : boundaryPoint b t = boundaryPoint b r) : t = r := by
  have hl := circulation_pos hb
  rcases lt_trichotomy t r with h|h|h
  · have hd : r-t ∈ Ioo (0:ℝ) (circulation b) :=
      ⟨sub_pos.mpr h,by linarith [ht.1]⟩
    exact (arc_distinct hb hd t (by simpa using he)).elim
  · exact h
  have hd : t-r ∈ Ioo (0:ℝ) (circulation b) :=
    ⟨sub_pos.mpr h,by linarith [ht.2]⟩
  exact (arc_distinct hb hd r (by simpa using he.symm)).elim

theorem centered_lift (hb : 0 < b) (f : ℝ → ℝ)
    (hc : ContinuousAt (fun t => boundaryPoint b (f t)) 0) :
    ∃ u : ℝ → ℝ, localLift (period b) f u ∧ ContinuousAt u 0 ∧
      ∀ t, boundaryPoint b (u t) = boundaryPoint b (f t) := by
  let L := circulation b
  let r := f 0
  let K := Icc (r-L/2) (r+L/2)
  have h (t : ℝ) : ∃ y ∈ K, ∃ m : ℤ, f t = y + m • L := by
    obtain ⟨z,hz,m,hm⟩ := HalfOrder.wrap (circulation_pos hb) (f t-r+L/2)
    refine ⟨z+r-L/2,⟨by linarith [hz.1],by linarith [show z ≤ L from hz.2]⟩,m,?_⟩
    change f t-r+L/2 = z+m • L at hm
    linear_combination hm
  choose u hu hm using h
  have he (t : ℝ) : boundaryPoint b (u t) = boundaryPoint b (f t) := by
    obtain ⟨m,h⟩ := hm t
    rw [h]
    exact ((arc_period hb).zsmul m _).symm
  have he₀ : u 0 = f 0 := centered_unique hb (hu 0) (he 0)
  refine ⟨u,⟨he₀,Eventually.of_forall hm⟩,?_,he⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let bad := K ∩ {z | ε ≤ dist z (u 0)}
  have hk : IsCompact bad := isCompact_Icc.inter_right
    (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hi := (hk.image (boundary_continuous b)).isClosed
  have ho : boundaryPoint b (f 0) ∉ boundaryPoint b '' bad := by
    rintro ⟨z,⟨hz,hz'⟩,hh⟩
    have he' : z = f 0 := centered_unique hb hz hh
    exact hε.not_ge (by simpa [he',he₀] using hz')
  filter_upwards [hc.eventually (hi.isOpen_compl.mem_nhds ho)] with t ht
  by_contra! h
  exact ht ⟨u t,⟨hu t,h⟩,he t⟩

def label (s : Survey) (n : Medium) (e : Bool) (x : Plane) (θ : ℝ) :=
  if e then (labels s n x θ).2 else (labels s n x θ).1

theorem label_boundary (h : Aligned s R) (d : SmoothDisk n R)
    (hx : ‖x‖ < s.b) (θ : ℝ) (e : Bool) :
    boundaryPoint s.b (label s n e x θ) =
      hitPoint s.b n x (orientedV n x e θ) := by
  have hb := s.hd.trans s.hb
  have hd := smaller d.simple hb.le h.radius.le
  have hu := orientedShot hb hd hx false θ
  have hv := orientedV_unit n x false θ
  obtain ⟨hq,he,_⟩ := hu.launch hv
  have hw := (d.chart hb h.radius).hits hq
  rw [position_eq] at he
  simp only [label,labels,h.entry,entryAt_val hx]
  cases e
  · exact he
  change boundaryPoint s.b
      (endpoint s.b (turn s.b n) (launchAt s.b n x (orientedV n x false θ))).2 = _
  have ht := hw.2
  rw [arc_point,hu.total hv,hu.forward hv] at ht
  simpa only [hitPoint,orientedV,Bool.false_eq_true,if_false,if_true,neg_neg] using ht

theorem label_continuous (h : Aligned s R) (d : SmoothDisk n R)
    (hc : ∀ e, Continuous (Function.uncurry (interiorMap n e)))
    (θ : ℝ) (e : Bool) :
    ContinuousOn (fun x => boundaryPoint s.b (label s n e x θ)) (ball (0:Plane) s.b) := by
  have hb := s.hd.trans s.hb
  have ht := rest_cont hb (smaller d.simple hb.le h.radius.le) (hc e)
  have hy : ContinuousOn (fun p : Face => hitPoint s.b n p.1 (orientedV n p.1 e p.2))
      (Boundary.interior s.b) := (hc e).comp_continuousOn (continuousOn_id.prodMk ht)
  apply (hy.comp (continuous_id.prodMk (continuous_const (y:=θ))).continuousOn
    (show MapsTo (fun x => (x,θ)) (ball (0:Plane) s.b) (Boundary.interior s.b) from
      fun _ hx => mem_ball_zero_iff.mp hx)).congr
  exact fun _ hx => label_boundary h d (mem_ball_zero_iff.mp hx) θ e

end Helmholtz.Simple.Upper.HalfOrder.Variation
end
