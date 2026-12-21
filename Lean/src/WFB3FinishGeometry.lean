import WFB3FinishRates
import FinishB1Paper
import FinishB2Ready
import FinishB3Stationary
import FinishB3Observation
import FinishB3Axis
import FinishB4Small

/-! §5. One collar is fixed on the whole compact closure. The same
survey is used for the travel-time bound, the stationary phase expansion
and the variable ray transform. Its last two scalar parameters affect
neither the travel-time function nor the outgoing axis. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set
open Helmholtz.Data (Medium)
open Helmholtz.Interfaces
open Helmholtz.HourD (CoreOptics)
open Helmholtz.Simple.Diff.Smoothing (SmoothBound simple_open)
open Helmholtz.Simple.PhaseLift
open HalfOrder.Variation (AxisJets frames_of_axis)
set_option maxHeartbeats 5200000
set_option synthInstance.maxSize 4096

variable {S : Set Medium} {hs : SimpleFamily S}
  {γ B ε β : ℝ} {l : ℕ} {H : Radial.Profile}

theorem Collar.measured (d : Collar hs γ) (hne : S.Nonempty)
    (hb : 0 < β) (hv : β ≤ 1) (hm : 5 ≤ (l:ℝ)+β)
    (hS : S ⊆ Diff.regular l β ε) (hf : SmoothBound S B)
    (o : CoreOptics) (fo : OpticalFormulas H) :
    Nonempty (RawGeometry S ((l:ℝ)+β)) := by
  have hop := simple_open o.peano
  have jets := d.jets hne
  have launch := d.launch hop fo.santalo
  have p := d.polar fo.sign jets
  have bounds := Uniform.reference_bounds d hne hf
  obtain ⟨obs,ht,hreg,htop⟩ := Uniform.reference_times d hne hf hS hb hv hm
  refine JetBounds.raw d bounds jets launch obs ht hreg htop ?_
  intro c L hc
  let s := instrument γ c L d.pos hc
  have aligned : Aligned s (1+3*γ) :=
    ⟨by change 1+γ < 1+3*γ; linarith [d.pos],rfl,rfl,rfl⟩
  have ax : AxisJets s S := Uniform.axis_four hs hne p.simple hf
    (zero_lt_one.trans (s.hd.trans s.hb)) s.hb aligned.radius
  exact frames_of_axis hop p hne aligned ax

theorem measured_geometry (hb : 0 < β) (hv : β ≤ 1) (hm : 5 ≤ (l:ℝ)+β)
    (o : CoreOptics) (fo : OpticalFormulas H)
    (S : Set Medium) (hne : S.Nonempty) (hs : SimpleFamily S)
    (hS : S ⊆ Diff.regular l β ε) (B : ℝ) (_hB : 1 ≤ B) (hf : SmoothBound S B) :
    Nonempty (RawGeometry S ((l:ℝ)+β)) := by
  obtain ⟨γ,d⟩ := collar_exists hs hne
  exact d.measured hne hb hv hm hS hf o fo

#print axioms measured_geometry
end Helmholtz.Simple.Upper.Incoming.Boundary
end
