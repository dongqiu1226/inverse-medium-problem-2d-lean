import FinishB2Extend

/-! At fixed Euclidean angle the unit Euclidean initial direction
is constant along each coordinate variation, even though the optical
speed changes. Both labels use the same real-valued differential. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder.Variation
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.Upper.Incoming Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint)
open Helmholtz.Simple.OpticalComparison (period)
open Helmholtz.P1S5Prior
open Set Metric Filter
open scoped Topology ContDiff
set_option maxHeartbeats 3500000

variable {S : Set Medium} {s : Survey} {n : Medium} {j : Fin 2} {x : Plane} {R : ℝ}
  {hs : SimpleFamily S}

theorem view_label (h : Aligned s R) (d : SmoothDisk n R) (e : Bool) (θ t : ℝ)
    (hx : ‖x‖ < s.b) (ht : boundaryPoint s.b t = boundaryPoint s.b (label s n e x θ)) :
    view s.b n (x,t) = normalize (if e then radial θ else -radial θ) := by
  have hb := s.hd.trans s.hb
  have hd := smaller d.simple hb.le h.radius.le
  have hh := orientedShot hb hd hx e θ
  rw [view_optical (p:=(x,t)) hb hd hx]
  change normalize (Boundary.axis n x (boundaryPoint s.b t)) = _
  rw [ht,label_boundary h d hx θ e,hitPoint,hh.axis_to (orientedV_unit _ _ _ _) hh.hit.1 hh.hit.2.le]
  have hp := inv_pos.mpr (Real.sqrt_pos.mpr (n.pos x))
  cases e
  · simpa only [orientedV,Bool.false_eq_true,if_false,opticalV,smul_neg] using
      normalize_scale hp (-radial θ)
  exact normalize_scale hp (radial θ)

theorem single_label (h : RegularPolar hs R) (hne : S.Nonempty) (hR : Aligned s R)
    (hj : AxisJets s S) (a : Param S) (ha : media hs a ∈ S)
    (e : Bool) (θ : ℝ) (j : Fin 2) (hx : ‖x‖ ≤ radiusMid s) :
    ∃ u : ℝ → ℝ, localLift (period s.b)
      (fun t => label s (media hs a) e (HalfOrder.line j x t) θ) u ∧
      HasDerivAt u (slopes s (media hs a) e j (s.entry (media hs a) x θ) x) 0 := by
  let n := media hs a
  let f := fun t => label s n e (HalfOrder.line j x t) θ
  have hd := smooth_disk hs hne a (h.simple a)
  have hc := label_continuous hR hd (continuous_interior_map hs hne a) θ e
  have hd' := hx.trans_lt (mid_lt s)
  have hx' := hd'.trans s.hb
  have hl : HalfOrder.line j x 0 ∈ ball (0:Plane) s.b :=
    mem_ball_zero_iff.mpr (by rw [line_zero];exact hx')
  have hf : ContinuousAt (fun t => boundaryPoint s.b (f t)) 0 :=
    (hc.continuousAt (isOpen_ball.mem_nhds hl)).comp (line_speed j x).continuousAt
  obtain ⟨u,hu,h₀,hb⟩ := centered_lift (zero_lt_one.trans (s.hd.trans s.hb)) f hf
  have he : u 0 = label s n e x θ := by rw [hu.1]; unfold f; rw [line_zero]
  have h₁ := (view_jets h hne hR.radius hj).regular ⟨n,ha⟩ (x,u 0) hd'
  have h₂ := transverse_view hs hne a (s.hd.trans s.hb) hR.radius (h.simple a) hx' (u 0)
  have heq : (fun t => view s.b n (HalfOrder.line j x t,u t)) =ᶠ[𝓝 0]
      fun _ => view s.b n (x,u 0) := by
    filter_upwards [(line_speed j x).continuousAt.eventually (isOpen_ball.mem_nhds hl)] with t ht
    exact (view_label hR hd e θ _ (mem_ball_zero_iff.mp ht) (hb t)).trans
      (view_label hR hd e θ _ hx' (congrArg _ he)).symm
  have hg := implicit_derivative h₁ h₂ h₀ heq
  have hi : slopes s n e j (s.entry n x θ) x = slopeAt (view s.b n) (x,u 0) j := by
    rw [he]
    cases e <;> exact (rowSlope_eq hx n j _).eq_of_nhds
  exact ⟨u,hu,hi.symm ▸ hg⟩

theorem slope_lifts (h : RegularPolar hs R) (hne : S.Nonempty) (hR : Aligned s R)
    (hj : AxisJets s S) (hc : ColumnJoint hs R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n ∈ S, ∃ p q : Slopes,
      Lifted s n p q ∧ SlopeControl s p B ∧ SlopeControl s q B := by
  obtain ⟨B,hB,hb⟩ := slope_budget h hne hR.radius hj hc
  refine ⟨B,hB,?_⟩
  intro n hn
  obtain ⟨a,rfl⟩ := covers hs hn
  refine ⟨_,_,?_,hb _ hn false,hb _ hn true⟩
  intro j x θ hx
  obtain ⟨u,hu,du⟩ := single_label h hne hR hj a hn false θ j hx
  obtain ⟨v,hv,dv⟩ := single_label h hne hR hj a hn true θ j hx
  exact ⟨u,v,hu,hv,du,dv⟩

#print axioms slope_lifts
end Helmholtz.Simple.Upper.HalfOrder.Variation
end
