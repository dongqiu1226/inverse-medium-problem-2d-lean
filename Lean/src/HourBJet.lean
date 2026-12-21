import HourBLeg

/-! The unsmoothed secondary amplitude has only one full derivative.
For the additional estimate on Yb use the derived transport equation on
a slightly larger ball and the first derivatives of Δφ and Δa. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Defect
open Helmholtz.Data (Medium Plane)
open Helmholtz.Paper.WKB
open Helmholtz.Concentration.BTwo (grad)
open MeasureTheory Set Filter Metric
open scoped Real ContDiff Topology
set_option maxHeartbeats 2200000

variable {n : Medium} {p : Beam} {y z x : Plane} {X : ChartMap} {d : Transport}
    {L r T u θ C δ k : ℝ}

structure JetPoint (p : Beam) (n : Medium) (y : Plane) (X : ChartMap)
    (T r C : ℝ) (z : Plane) : Prop where
  chart : ∃ u θ, X u θ = z ∧ PolarBeam p n y X T r u θ
  velocity : ContDiffAt ℝ 1 p.Y z
  bounded : ‖p.Y z‖ ≤ C
  derivative : ‖fderiv ℝ p.Y z‖ ≤ C
  secondary : |p.b z| ≤ C
  correction : ‖fderiv ℝ p.b z‖ ≤ C
  lap : |laplace p.φ z| ≤ C
  curvature : DifferentiableAt ℝ (laplace p.φ) z ∧ ‖fderiv ℝ (laplace p.φ) z‖ ≤ C
  leading : DifferentiableAt ℝ (laplace p.a) z ∧ ‖fderiv ℝ (laplace p.a) z‖ ≤ C

theorem JetPoint.transport_eq (h : JetPoint p n y X T r C z) :
    2*transport p.Y p.b z + laplace p.φ z*p.b z = -laplace p.a z := by
  obtain ⟨u,θ,rfl,hp⟩ := h.chart
  exact hp.identities.2.2.2

theorem JetPoint.outer (h : JetPoint p n y X T r C z) (hL : 1 ≤ L)
    (hy : ‖y‖ ≤ L) (hz : L < ‖z‖) : OuterRay p z L := by
  obtain ⟨u,θ,rfl,hp⟩ := h.chart
  exact hp.outer hL hy hz

def JetTube (p : Beam) (n : Medium) (y : Plane) (X : ChartMap)
    (T r C δ : ℝ) (x : Plane) :=
  ∀ z ∈ closedBall x δ, JetPoint p n y X T r C z

theorem JetTube.secant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} (h : JetTube p n y X T r C δ x)
    (hd : 0 ≤ δ) (hz : ‖z-x‖ ≤ δ)
    (hf : ∀ w, JetPoint p n y X T r C w →
      DifferentiableAt ℝ f w ∧ ‖fderiv ℝ f w‖ ≤ C) :
    ‖f z - f x‖ ≤ C*‖z-x‖ := by
  exact (convex_closedBall x δ).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw ↦ (hf w (h w hw)).1) (fun w hw ↦ (hf w (h w hw)).2)
    (mem_closedBall_self hd) (by rwa [mem_closedBall,dist_eq_norm])

theorem JetTube.along (h : JetTube p n y X T r C δ x)
    (hd : 0 ≤ δ) (hc : 0 ≤ C) (hz : ‖z-x‖ ≤ δ) :
    |transport p.Y p.b z - transport p.Y p.b x| ≤ (C+C*C)*‖z-x‖ := by
  have hx := h x (mem_closedBall_self hd)
  have hp := h z (by rwa [mem_closedBall,dist_eq_norm])
  have h₁ := h.secant (f:=laplace p.φ) hd hz (fun _ hj ↦ hj.curvature)
  have h₂ := h.secant (f:=laplace p.a) hd hz (fun _ hj ↦ hj.leading)
  have h₃ := h.secant (f:=p.b) hd hz
    (fun w hj ↦ ⟨p.smooth.differentiable (by simp) w,hj.correction⟩)
  rw [Real.norm_eq_abs] at h₁ h₂ h₃
  have ha : |laplace p.φ z*(p.b z-p.b x)| ≤ C*(C*‖z-x‖) := by
    rw [abs_mul]
    exact mul_le_mul hp.lap h₃ (abs_nonneg _) hc
  have hb : |(laplace p.φ z-laplace p.φ x)*p.b x| ≤ C*‖z-x‖*C := by
    rw [abs_mul]
    exact mul_le_mul h₁ hx.secondary (abs_nonneg _) (mul_nonneg hc (norm_nonneg _))
  rw [abs_le] at ha hb h₂ ⊢
  constructor <;> nlinarith only [hp.transport_eq,hx.transport_eq,ha.1,ha.2,hb.1,hb.2,
    h₂.1,h₂.2,mul_nonneg hc (norm_nonneg (z-x))]

theorem JetTube.transport_data (h : JetTube p n y X T r C δ x)
    (hc : 0 ≤ C) (hm : C+C*C ≤ d.M) (hk : 0 < k) (he : ε k ≤ δ) :
    TransportData p.Y p.b x (ε k) d.M := by
  have hd := (ε_pos hk).le.trans he
  have hx := h x (mem_closedBall_self hd)
  have hC : C ≤ d.M := (le_add_of_nonneg_right (mul_self_nonneg C)).trans hm
  refine ⟨hx.velocity.differentiableAt one_ne_zero,hx.derivative.trans hC,?_⟩
  intro z hz
  have hz' := hz.trans he
  have hp := h z (by rwa [mem_closedBall,dist_eq_norm])
  refine ⟨hp.secondary.trans hC,hp.correction.trans hC,hp.bounded.trans hC,?_,?_,?_⟩
  · rw [← Real.norm_eq_abs]
    exact (h.secant hd hz' (fun w hj ↦ ⟨p.smooth.differentiable (by simp) w,hj.correction⟩)).trans
      (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  · exact (h.secant hd hz' (fun _ hj ↦
      ⟨hj.velocity.differentiableAt one_ne_zero,hj.derivative⟩)).trans
      (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  exact (h.along hd hc hz').trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))

theorem JetTube.prepared (h : JetTube p n y X T r C δ x)
    (hc : 0 ≤ C) (hm : C+C*C ≤ d.M) (hk : 0 < k) (he : ε k ≤ δ) :
    Prepared d p n k x := by
  have hx := h x (mem_closedBall_self ((ε_pos hk).le.trans he))
  obtain ⟨u,θ,rfl,hp⟩ := hx.chart
  obtain ⟨_,h₁,h₂,h₃⟩ := hp.identities
  have hC : C ≤ d.M := (le_add_of_nonneg_right (mul_self_nonneg C)).trans hm
  exact ⟨h.transport_data hc hm hk he,hp.phase,hp.lead,hp.velocity,h₁,hx.lap.trans hC,h₂,h₃⟩

#print axioms JetTube.along
#print axioms JetTube.prepared
end Helmholtz.Simple.Upper.Defect
end
