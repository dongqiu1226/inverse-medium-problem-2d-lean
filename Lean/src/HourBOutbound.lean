import HourBShell
import GeWKBRadial

/-! On the outer annulus the last straight leg determines the direction
of transport. The quantitative gap for YΨ follows from the two
radial projections and the inner disk containing the viewer. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect
open Helmholtz.Data (Medium Plane)
open Helmholtz.Radial (Profile Relations)
open Helmholtz.Concentration.BTwo (grad grad_eval)
open Helmholtz.Paper.WKB
open Helmholtz.Direct.Comparison (freeField freeKernel)
open MeasureTheory Set Filter Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 2300000

variable {s : Survey} {a : Settings s} {d : Transport} {p : Beam} {χ η : ScalarField}
    {H : Profile} {k t : ℝ} {x z : Plane}

theorem radial_vector (he : z ≠ x) :
    grad (radialDist x) z = ‖z-x‖⁻¹ • (z-x) := by
  have hr := norm_sub_pos_iff.mpr he
  have h (i : Fin 2) : dirOne (radialDist x) z i = ‖z-x‖⁻¹*(z-x) i := by
    rw [← (radius_jet he i).1]
    field_simp
  ext i
  have hh := h i
  fin_cases i <;> simpa [grad,dirOne,smul_eq_mul] using hh

def invSpeed (p : Beam) (x z : Plane) := (transport p.Y (totalPhase p x) z)⁻¹

structure OuterRay (p : Beam) (z : Plane) (L : ℝ) : Prop where
  regular : LocalC p.φ z
  gradient : p.Y z = grad p.φ z
  unit : ‖p.Y z‖ = 1
  straight : ∃ w : Plane, ‖w‖ ≤ L ∧ ∃ t : ℝ, 0 < t ∧ z = w + t • p.Y z

theorem OuterRay.speed {L : ℝ} (h : OuterRay p z L)
    (hx : ‖x‖ ≤ L) (hz : L < ‖z‖) :
    0 < transport p.Y (totalPhase p x) z := by
  have he : z ≠ x := fun hc ↦ hz.not_ge (hc.symm ▸ hx)
  obtain ⟨h₁,h₂⟩ := outer_positive ((norm_nonneg _).trans hx)
    hz le_rfl hx h.unit h.straight
  have hφ : totalPhase p x = p.φ + radialDist x := rfl
  rw [transport,hφ,fderiv_add h.regular.diff (radius_smooth he).diff,
    ContinuousLinearMap.add_apply,← grad_eval,← grad_eval,← h.gradient,radial_vector he,
    ← inner_add_left,real_inner_comm]
  exact h₁.trans_le h₂

theorem OuterRay.normalized {L : ℝ} (h : OuterRay p z L)
    (hx : ‖x‖ ≤ L) (hz : L < ‖z‖) :
    invSpeed p x z * transport p.Y (totalPhase p x) z = 1 :=
  inv_mul_cancel₀ (h.speed hx hz).ne'

structure Annulus (a : Settings s) (d : Transport) (p : Beam) (χ : ScalarField)
    (H : Profile) (k t : ℝ) : Prop where
  support : active χ ⊆ a.d.region
  exterior : ∀ z ∈ a.d.region, a.L < ‖z‖
  separated : ∀ z ∈ a.d.region, 2*d.r < ‖z-pole s t‖
  ray : ∀ z ∈ a.d.region, OuterRay p z a.L
  y : ∀ z ∈ a.d.region, ContDiffAt ℝ 1 p.Y z
  lead : jetBound p.Y a.d.region 3 a.d.B (asComplex p.a)
  corrections : ∀ z ∈ a.d.region, TransportData p.Y p.b z (ε k) d.M
  bound : amplitudeCap d.w d.M ≤ a.d.B
  reciprocal : ∀ x, ‖x‖ ≤ a.L →
    jetBound p.Y a.d.region 2 a.d.A (asComplex (invSpeed p x))
  divergence : ∀ x, ‖x‖ ≤ a.L →
    jetBound p.Y a.d.region 2 a.d.A (drift p.Y (invSpeed p x))
  hankel : ∀ x, ‖x‖ ≤ a.L →
    jetBound p.Y a.d.region 3 a.d.D (shellFactor χ H k x)

theorem Annulus.off (h : Annulus a d p χ H k t)
    (hx : ‖x‖ ≤ a.L) (hz : z ∈ a.d.region) : z ≠ x := by
  intro he
  exact (h.exterior z hz).not_ge (by rwa [he])

theorem Annulus.phi (h : Annulus a d p χ H k t) (hx : ‖x‖ ≤ a.L) :
    ContDiffOn ℝ 1 (totalPhase p x) a.d.region := by
  intro z hz
  exact (((h.ray z hz).regular.here.add (radius_smooth (h.off hx hz)).here).of_le
    (by norm_num : (1:WithTop ℕ∞) ≤ 2)).contDiffWithinAt

theorem Annulus.weight (h : Annulus a d p χ H k t) (hx : ‖x‖ ≤ a.L) :
    ContDiffOn ℝ 1 (normalizedField p.Y (invSpeed p x)) a.d.region := by
  intro z hz
  have hψ : ContDiffAt ℝ 2 (totalPhase p x) z :=
    (h.ray z hz).regular.here.add (radius_smooth (h.off hx hz)).here
  have hd : ContDiffAt ℝ 1 (fderiv ℝ (totalPhase p x)) z :=
    hψ.fderiv_right (by norm_num)
  have he := (h.ray z hz).speed hx (h.exterior z hz)
  exact (((hd.clm_apply (h.y z hz)).inv he.ne').smul (h.y z hz)).contDiffWithinAt

theorem Annulus.secondary (h : Annulus a d p χ H k t) (hk : 0 < k) :
    jetBound p.Y a.d.region 2 a.d.B (asComplex (p.smoothed d k)) :=
  increase_jet (uniform_second_amplitude Helmholtz.Paper.WKB.WFB1.convolution_rules d.weight d.smooth p.smooth
    (show 0 < ε k from inv_pos.mpr (Real.sqrt_pos.mpr hk)) d.hm h.y h.corrections) h.bound

#print axioms OuterRay.speed
#print axioms Annulus.weight
#print axioms Annulus.secondary
end Helmholtz.Simple.Upper.Defect
end
