import NextB2Lifts
import NextD1Optical

/-! Construction of Variations using the actual boundary cylinder.
The remaining uniform inputs are geometric bounds for arclength
representatives and the two-point geodesic as the metric changes. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder.Variation
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayForms
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.Upper.Incoming Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.P1S5Prior
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real
set_option maxHeartbeats 3800000

variable {s : Survey} {a : Medium} {S : Set Medium} {hs : SimpleFamily S}
  {A B M R δ : ℝ}

structure Frame (s : Survey) (S : Set Medium) (a : Medium) (A B M R δ : ℝ)
    (hr : s.b < R) (d : SmoothDisk a R) : Prop where
  rate_bound : ∀ z ∈ boxK s.b, rate s.b a z.1 z.2 ≤ A^2
  lifts : ∃ p q : Slopes, Lifted s a p q ∧
    ∀ j i, CompactJets s (factors s a p q j i) B
  size : Bounded (actual d hr) M
  segments : ∀ b ∈ S, energyError a b < δ → ∃ p : Segment s a b R, Stable p M

theorem of_frames (hs : SimpleFamily S) (hne : S.Nonempty)
    (hr : s.b < R) (hA : 0 < A) (hB : 0 ≤ B) (hδ : 0 < δ)
    (hd : ∀ a ∈ S, SimpleDisc a R)
    (hf : ∀ a ∈ S, ∀ d : SmoothDisk a R, Frame s S a A B M R δ hr d) :
    Variations s S := by
  obtain ⟨c,H,B₀,_,_,_,hn⟩ := regular_prior hs hne
  obtain ⟨D,hd₀,hp⟩ := Scales.uniform hs
  have hu (a : Medium) (ha : a ∈ S) : ∀ z, a.n z ≤ H := fun z => ((hn a ha).2.1 z).2
  have hR (a : Medium) (ha : a ∈ S) : SmoothDisk a R := by
    obtain ⟨u,rfl⟩ := covers hs ha
    exact smooth_disk hs hne u (hd _ ha)
  have hrate (a : Medium) (ha : a ∈ S) : LapRate s.b a (rate s.b a) := by
    obtain ⟨u,rfl⟩ := covers hs ha
    exact lap_rate hs hne u (s.hd.trans s.hb) hr (hd _ ha)
  let G := max (Scales.cost D) (max (2*M^2) (max (M*D+D*M^2) (farPrice s H)))
  refine ⟨A,volumePrice s B,Real.sqrt H,G,min δ 1,hA,lt_min hδ one_pos,?_⟩
  intro a ha
  let da := hR a ha
  have hc := da.chart (s.hd.trans s.hb) hr
  have g := hf a ha da
  let e : EndpointE s A := makeEndpoint hc (hrate a ha) g.rate_bound
  have he : ∀ᵐ q ∂incomingMeasure s.b, Hits s.b a q (e.pt q) :=
    (ae_window s.b).mono fun _ h => hc.hits h
  obtain ⟨p,q,hl,hm⟩ := g.lifts
  refine ⟨e,factors s a p q,motion_of_lifts (hn a ha).1 hl e rfl,
    fun j i => (hm j i).amplitude hB,incoming_chords da hr (hu a ha),?_⟩
  intro C hC hAC
  unfold G at hC
  simp only [_root_.max_le_iff] at hC
  obtain ⟨hi,hj,hk,ht⟩ := hC
  let E := raiseEndpoint e hA.le hAC
  refine ⟨?_,?_,?_⟩
  · intro b hb hx
    exact Scales.at_error (hp a ha b hb) (hx.le.trans (min_le_right _ _)) hi
  · intro b hb hx
    obtain ⟨r,hr'⟩ := g.segments b hb (hx.trans_le (min_le_left _ _))
    have hx₁ := hx.le.trans (min_le_right _ _)
    have hp' := hp a ha b hb
    have hk' := Scales.at_error hp' hx₁ hi
    obtain ⟨hu',hv'⟩ := jet_sizes hp' hx₁ hi
    exact ⟨close da hr E he r hr' (hp'.smooth.of_le (by norm_num))
      hu' hv' hk'.pos hk'.pos' hj⟩
  intro b hb _
  exact ⟨distant da (hR b hb) hr (hu a ha) (hu b hb) E he g.size (hp a ha b hb) hk ht⟩

theorem regular_variations (h : RegularPolar hs R) (hne : S.Nonempty)
    (hr : s.b < R) (hA : 0 < A) (hB : 0 ≤ B) (hδ : 0 < δ)
    (hf : ∀ a ∈ S, ∀ d : SmoothDisk a R, Frame s S a A B M R δ hr d) :
    Variations s S := by
  refine of_frames hs hne hr hA hB hδ ?_ hf
  intro a ha
  obtain ⟨u,rfl⟩ := covers hs ha
  exact h.simple u

end Helmholtz.Simple.Upper.HalfOrder.Variation
end
