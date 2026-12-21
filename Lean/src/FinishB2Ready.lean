import FinishB2Project
import FinishB2Joint

/-! The three geometric estimates in the frame of the physical
survey. All choices, including the radius of the near-pair test,
are independent of the two sampled coefficients. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder.Variation
open Helmholtz.Data (Medium energyError Plane)
open Helmholtz.Interfaces
open Helmholtz.Simple.Upper.Incoming Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.P1S5Prior
open Set Metric
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 1024

variable {S : Set Medium} {s : Survey} {R K : ℝ} {hs : SimpleFamily S}

theorem differential_segments (ho : SimpleOpen) (hs : SimpleFamily S) (hne : S.Nonempty)
    (hd : ∀ k, SimpleDisc (media hs k) R) (hr : s.b < R) :
    ∃ M δ : ℝ, 0 < δ ∧ ∀ a ∈ S, ∀ b ∈ S, energyError a b < δ →
      ∃ p : Segment s a b R, Differential p M := by
  obtain ⟨σ,δ,hδ,h⟩ := PencilLine.stock ho hs hne hd
  obtain ⟨C,hC,hb⟩ := σ.constants s hr
  obtain ⟨D,_,hp⟩ := Scales.uniform hs
  refine ⟨PencilLine.price C,δ,hδ,?_⟩
  intro a ha b h' he
  obtain ⟨l⟩ := h a ha b h' he
  exact ⟨l.segment hr,l.differential hr (l.drift hr (hp a ha b h') hC hb)⟩

theorem segments (ho : SimpleOpen) (hs : SimpleFamily S) (hne : S.Nonempty)
    (hd : ∀ k, SimpleDisc (media hs k) R) (hr : s.b < R) :
    ∃ M δ : ℝ, 0 < δ ∧ ∀ a ∈ S, ∀ b ∈ S, energyError a b < δ →
      ∃ p : Segment s a b R, Stable p M := by
  obtain ⟨M,δ,hδ,h⟩ := differential_segments ho hs hne hd hr
  refine ⟨M,δ,hδ,?_⟩
  intro a ha b hb he
  obtain ⟨p,hp⟩ := h a ha b hb he
  exact ⟨p,hp.stable⟩

theorem geodesic_variations (ho : SimpleOpen) (h : RegularPolar hs R) (hne : S.Nonempty)
    (aligned : Aligned s R) (hj : AxisJets s S) : Variations s S := by
  have hc : ColumnJoint hs R :=
    ⟨Flow.velocity_joint hs hne h.simple,Flow.velocity_derivative_joint hs hne h.simple⟩
  obtain ⟨B,hB,hl⟩ := slope_lifts h hne aligned hj hc
  obtain ⟨M,δ,hδ,hd⟩ := differential_segments ho hs hne h.simple aligned.radius
  exact of_geodesics h hne aligned.radius hB hδ
    (rate_joint h hne (s.hd.trans s.hb) aligned.radius).continuousOn hl hd

theorem frames_of_axis (ho : SimpleOpen) (h : RegularPolar hs R) (hne : S.Nonempty)
    (aligned : Aligned s R) (hj : AxisJets s S) :
    ∃ A B M δ : ℝ, 0 < A ∧ 0 ≤ B ∧ 0 < δ ∧ ∀ a ∈ S, ∀ da : SmoothDisk a R,
      Frame s S a A B M R δ aligned.radius da := by
  letI : CompactSpace (Param S) := isCompact_iff_compactSpace.mp (compact_family hs)
  have hρ := rate_joint h hne (s.hd.trans s.hb) aligned.radius
  have hc : ColumnJoint hs R :=
    ⟨Flow.velocity_joint hs hne h.simple,Flow.velocity_derivative_joint hs hne h.simple⟩
  obtain ⟨B,hB,hl⟩ := slope_lifts h hne aligned hj hc
  obtain ⟨M,δ,hδ,hd⟩ := differential_segments ho hs hne h.simple aligned.radius
  obtain ⟨L,hL,hu⟩ := uniform_factors s hs hne hB
  obtain ⟨K,hk⟩ := ((isCompact_univ (X:=Param S)).prod (compact_box s.b)).exists_bound_of_continuousOn
    hρ.continuousOn
  refine ⟨1+|K|,L,M,δ,by positivity,hL,hδ,?_⟩
  intro a ha da
  obtain ⟨p,q,hh,hp,hq⟩ := hl a ha
  refine ⟨?_,⟨p,q,hh,hu a ha p q hp hq⟩,?_,?_⟩
  · intro z hz
    obtain ⟨k,he⟩ := covers hs ha
    have h' := hk (k,z) ⟨mem_univ _,hz⟩
    change ‖rate s.b (media hs k) z.1 z.2‖ ≤ K at h'
    rw [he,Real.norm_eq_abs] at h'
    exact (le_abs_self _).trans (h'.trans (by
      nlinarith [le_abs_self K,abs_nonneg K,sq_nonneg |K|]))
  · obtain ⟨r,hr⟩ := hd a ha a ha (by simpa [energyError] using hδ)
    rw [← r.track_zero da aligned.radius]
    exact hr.bounded _ (left_mem_Icc.mpr zero_le_one)
  intro b hb he
  obtain ⟨r,hr⟩ := hd a ha b hb he
  exact ⟨r,hr.stable⟩

theorem frames (ho : SimpleOpen) (h : RegularPolar hs R) (hne : S.Nonempty)
    (aligned : Aligned s R) (hj : AxisJets s S)
    (hreg : ∀ a ∈ S, PhaseLift.Regular (regularTime s a) K) :
    ∃ A B M δ : ℝ, 0 < A ∧ 0 ≤ B ∧ 0 < δ ∧ ∀ a ∈ S, ∀ da : SmoothDisk a R,
      Frame s S a A B M R δ aligned.radius da := by
  obtain ⟨M,δ,hδ,hd⟩ := segments ho hs hne h.simple aligned.radius
  exact all_frames h hne aligned hj hreg hδ hd

#print axioms differential_segments
#print axioms geodesic_variations
#print axioms frames_of_axis
#print axioms segments
#print axioms frames
end Helmholtz.Simple.Upper.HalfOrder.Variation
end
