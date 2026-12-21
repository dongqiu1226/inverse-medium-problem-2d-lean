import FinishB2Lifted
import FinishB1Joint

/-! A single radius and a single set of constants serve every
member of the prior. These are exactly the frame fields required
by the measured optical construction. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder.Variation
open Helmholtz.Data (Medium energyError Plane)
open Helmholtz.Interfaces
open Helmholtz.Simple.Upper.Incoming Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.P1S5Prior
open Set Metric
set_option maxHeartbeats 2800000

variable {S : Set Medium} {s : Survey} {R K M δ : ℝ} {hs : SimpleFamily S}

theorem all_frames (h : RegularPolar hs R) (hne : S.Nonempty) (aligned : Aligned s R)
    (hj : AxisJets s S)
    (hreg : ∀ a ∈ S, PhaseLift.Regular (regularTime s a) K)
    (hδ : 0 < δ)
    (hd : ∀ a ∈ S, ∀ b ∈ S, energyError a b < δ →
      ∃ p : Segment s a b R, Stable p M) :
    ∃ A B M δ : ℝ, 0 < A ∧ 0 ≤ B ∧ 0 < δ ∧ ∀ a ∈ S, ∀ da : SmoothDisk a R,
      Frame s S a A B M R δ aligned.radius da := by
  obtain ⟨A,hA,hρ⟩ := rate_budget h hne aligned.radius hreg
  have hc : ColumnJoint hs R :=
    ⟨Flow.velocity_joint hs hne h.simple,Flow.velocity_derivative_joint hs hne h.simple⟩
  obtain ⟨B,hB,hl⟩ := slope_lifts h hne aligned hj hc
  obtain ⟨L,hL,hu⟩ := uniform_factors s hs hne hB
  refine ⟨A,L,M,δ,hA,hL,hδ,?_⟩
  intro a ha da
  obtain ⟨p,q,hh,hp,hq⟩ := hl a ha
  obtain ⟨r,hr⟩ := hd a ha a ha (by simpa [energyError] using hδ)
  refine ⟨hρ a ha,⟨p,q,hh,hu a ha p q hp hq⟩,?_,hd a ha⟩
  rw [← r.track_zero da aligned.radius]
  exact (hr 0 (left_mem_Icc.mpr zero_le_one)).left

#print axioms all_frames
end Helmholtz.Simple.Upper.HalfOrder.Variation
end
