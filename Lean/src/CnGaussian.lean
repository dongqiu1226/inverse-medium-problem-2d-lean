import CnMoving
import CnClamp

/-!
Appendix A. The Gaussian-curvature coefficient uses the very same ambient conformal factor as the connection.
-/
noncomputable section
open Set Filter
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening.Frenet
namespace Helmholtz.Concentration.Shortening.Rounding.Evolution

variable {m : Fn} {P : ℝ → ℝ} {Y : Family} {I : Set ℝ} {C t u : ℝ}

def ambient (m : Fn) (Y : Family) : Scalar := fun t u =>
  let logm := logFactor m
  let x := Y t u
  (-(T (T logm) (x 0) (x 1) + U (U logm) (x 0) (x 1))/(conformal m x)^2)

theorem chart_gaussian (g : ShorteningLaw m I Y P) (ht : t ∈ I) (u : ℝ)
    (θ : Scalar) :
    (chart m P (coordinates P Y) θ).gaussian t u = ambient m Y t u := by
  rw [Chart.gaussian,chart_scale g ht]
  simp only [ambient,Chart.eval,chart,material,coordinates_at Y (g.positive _ ht),proj_eval]

theorem hessian_axis {f : Scalar} (h : smoothNear f (t,u)) :
    ContinuousAt (unpair (T (T f))) (t,u) ∧ ContinuousAt (unpair (U (U f))) (t,u) := by
  have he : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ (unpair f))) (t,u) :=
    h.grad.fderiv_right (by norm_num)
  have hc (v : Axes) : ContinuousAt
      (fun z => fderiv ℝ (fderiv ℝ (unpair f)) z v v) (t,u) :=
    (he.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const
  constructor
  · apply (hc (1,0)).congr_of_eventuallyEq
    filter_upwards [h.near] with z hz
    change T (T f) z.1 z.2 = _
    rw [coordinate_T hz.twice.first,hz.T_formula.fderiv_eq,second_eval hz]
  · apply (hc (0,1)).congr_of_eventuallyEq
    filter_upwards [h.near] with z hz
    change U (U f) z.1 z.2 = _
    rw [coordinate_U hz.twice.second,hz.U_formula.fderiv_eq,second_eval hz]

theorem ambient_at (hs : ContDiff ℝ ∞ m) (hm : Coefficient m C)
    (h : Classical I Y) (ht : t ∈ I) (u : ℝ) :
    ContinuousAt (unpair (ambient m Y)) (t,u) := by
  have hc := h.smooth _ ht u
  have hx : ContinuousAt (fun z => (Y z.1 z.2 0,Y z.1 z.2 1)) (t,u) :=
    (component_smooth hc 0).continuousAt.prodMk (component_smooth hc 1).continuousAt
  obtain ⟨h₁,h₂⟩ := hessian_axis (lambda_smooth hs hm (Y t u 0) (Y t u 1))
  have ha := (conformal_smooth hs hm).continuous.continuousAt.comp hc.continuousAt
  have hne : conformal m (Y t u)^2 ≠ 0 := by rw [conformal_sq hm]; exact (hm.pos _).ne'
  exact ((h₁.comp (f := fun z : Axes => (Y z.1 z.2 0,Y z.1 z.2 1)) (x := (t,u)) hx).add (h₂.comp (f := fun z : Axes => (Y z.1 z.2 0,Y z.1 z.2 1)) (x := (t,u)) hx)).neg.div (ha.pow 2) hne

theorem curvature_period (hm : Coefficient m C) (h : Classical I Y) (P : ℝ → ℝ)
    (ht : t ∈ I) (ho : I ∈ 𝓝 t) : Function.Periodic (curvature m P Y t) 1 := by
  have hp := (h.embedded _ ht).periodic
  have hd := (h.embedded _ ht).smooth.differentiable (by norm_num)
  intro v
  rw [curvature_wedge hm,curvature_wedge hm,hp v,velocity_periodic h ht ho v,
    show tangent Y t (v+1) = tangent Y t v from derivative_periodic hd hp v]

theorem Running.later (hI : Running I) (ht : t ∈ I) (ht' : 0 < t) :
    ∃ b ∈ I, t < b := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (hI.positive _ ht ht')
  refine ⟨t+ε/2,he ?_,by linarith⟩
  rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos (by positivity)]
  linarith

theorem curvature_differences (hs : ContDiff ℝ ∞ m) (hm : Coefficient m C)
    (h : Classical I Y) (g : ShorteningLaw m I Y P) (ht : t ∈ I) (ho : I ∈ 𝓝 t)
    {k : Scalar} (u : ℝ) (he : unpair k =ᶠ[𝓝 (t,u)] unpair (curvature m P Y)) :
    DifferentiableAt ℝ (k t) u ∧ DifferentiableAt ℝ (U k t) u ∧ ContinuousAt (U (U k) t) u := by
  have hk : smoothNear (curvature m P Y) (t,u) := by
    filter_upwards [(continuous_fst.continuousAt (x := (t,u))).preimage_mem_nhds ho] with z hz
    exact (speeds_smooth hs hm h g hz z.2).2
  have hd := hk.transfer he
  exact ⟨hd.once.second.differentiableAt,hd.twice.second.second.differentiableAt,hd.second_cont⟩

#print axioms chart_gaussian
#print axioms hessian_axis
#print axioms ambient_at
#print axioms curvature_period
#print axioms Running.later
#print axioms curvature_differences

end Helmholtz.Concentration.Shortening.Rounding.Evolution
end
