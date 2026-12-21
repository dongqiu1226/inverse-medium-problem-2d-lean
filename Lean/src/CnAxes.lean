import CnCurvature

/-!
Appendix A. Formulae for the material-coordinate chart, including the sign of its Levi-Civita connection.
-/
noncomputable section
open Set Filter
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening.Frenet
namespace Helmholtz.Concentration.Shortening.Rounding.Evolution

variable {m : Fn} {P : ℝ → ℝ} {Y : Family} {I : Set ℝ} {C t u : ℝ}

def axis (P : ℝ → ℝ) (Y : Family) (i : Fin 2) : Scalar :=
  fun s v => proj i (material P (coordinates P Y) (s,v))

theorem axis_eq (g : ShorteningLaw m I Y P) (ht : t ∈ I) (ho : I ∈ 𝓝 t)
    (u : ℝ) (i : Fin 2) : unpair (axis P Y i) =ᶠ[𝓝 (t,u)] unpair (component Y i) := by
  filter_upwards [material_eq g ht ho u] with z hz
  change proj i (material P (coordinates P Y) z) = _
  rw [hz,proj_eval]
  rfl

theorem axis_smooth (h : Classical I Y) (g : ShorteningLaw m I Y P)
    (ht : t ∈ I) (ho : I ∈ 𝓝 t) (u : ℝ) (i : Fin 2) :
    smoothNear (axis P Y i) (t,u) := by
  apply smoothNear.transfer (f := component Y i) _ (axis_eq g ht ho u i)
  filter_upwards [(continuous_fst.continuousAt (x := (t,u))).preimage_mem_nhds ho] with z hz
  exact component_smooth (h.smooth z.1 hz z.2) i

theorem axis_U (h : Classical I Y) (g : ShorteningLaw m I Y P)
    (ht : t ∈ I) (u : ℝ) (i : Fin 2) :
    U (axis P Y i) t u = tangent Y t u i := by
  have he : axis P Y i t = component Y i t := by
    funext v
    simp only [axis,material,coordinates_at Y (g.positive _ ht),proj_eval,component]
  exact (congrArg (fun a : ℝ → ℝ => deriv a u) he).trans (component_U h ht u i)

theorem axis_T (h : Classical I Y) (g : ShorteningLaw m I Y P)
    (ht : t ∈ I) (ho : I ∈ 𝓝 t) (u : ℝ) (i : Fin 2) :
    T (axis P Y i) t u = velocityAt Y t u i := by
  have hc : ContinuousAt (fun s => (s,u)) t := continuousAt_id.prodMk continuousAt_const
  have he : (fun s => axis P Y i s u) =ᶠ[𝓝 t] (fun s => component Y i s u) :=
    hc.eventually (axis_eq g ht ho u i)
  exact he.deriv_eq.trans (component_T h ht u i)

theorem chart_scale (g : ShorteningLaw m I Y P) (ht : t ∈ I) (u : ℝ) (θ : Scalar) :
    (chart m P (coordinates P Y) θ).scale t u = conformal m (Y t u) := by
  simp only [Chart.scale,Chart.eval,chart,logFactor,material,
    coordinates_at Y (g.positive _ ht),proj_eval,pair_coordinates,conformal]

theorem chart_omega (hm : Coefficient m C) (h : Classical I Y)
    (g : ShorteningLaw m I Y P) (ht : t ∈ I) (ho : I ∈ 𝓝 t) (u : ℝ) (θ : Scalar) :
    (chart m P (coordinates P Y) θ).ω t u =
      -(wedge (tangent Y t u) (force m (Y t u))/2) := by
  let x := axis P Y 0
  let y := axis P Y 1
  change connection (T (logFactor m) (x t u) (y t u))
    (U (logFactor m) (x t u) (y t u)) (U x t u) (U y t u) = _
  have hx : x t u = Y t u 0 := (axis_eq g ht ho u 0).self_of_nhds
  have hy : y t u = Y t u 1 := (axis_eq g ht ho u 1).self_of_nhds
  rw [hx,hy,(log_axes hm _ _).1,(log_axes hm _ _).2,pair_coordinates,
    show U x t u = _ from axis_U h g ht u 0,show U y t u = _ from axis_U h g ht u 1]
  unfold connection wedge
  ring

theorem scale_tangent (g : ShorteningLaw m I Y P) (ht : t ∈ I) (u : ℝ) (i : Fin 2) :
    conformal m (Y t u)*tangent Y t u i = width P t * direction m P Y t u i := by
  have hp := g.positive _ ht
  simp only [width,direction,normalize,PiLp.smul_apply,smul_eq_mul]
  field_simp

theorem scale_velocity (hm : Coefficient m C) (g : ShorteningLaw m I Y P)
    (ht : t ∈ I) (u : ℝ) :
    conformal m (Y t u)*velocityAt Y t u 0 =
      slip m P Y t u*direction m P Y t u 0 - curvature m P Y t u*direction m P Y t u 1 ∧
    conformal m (Y t u)*velocityAt Y t u 1 =
      slip m P Y t u*direction m P Y t u 1 + curvature m P Y t u*direction m P Y t u 0 := by
  have he := norm_components (unit_dir hm g ht u)
  simp only [slip,curvature,pair_formula,wedge]
  constructor
  · linear_combination -conformal m (Y t u)*velocityAt Y t u 0*he
  · linear_combination -conformal m (Y t u)*velocityAt Y t u 1*he

#print axioms axis_eq
#print axioms axis_smooth
#print axioms axis_U
#print axioms axis_T
#print axioms chart_scale
#print axioms chart_omega
#print axioms scale_tangent
#print axioms scale_velocity

end Helmholtz.Concentration.Shortening.Rounding.Evolution
end
