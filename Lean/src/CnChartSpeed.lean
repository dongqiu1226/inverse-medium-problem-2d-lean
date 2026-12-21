import CnGaussianJet

/-!
Appendix A. Recover normal and tangential speeds and ambient curvature from any admissible angular chart. The strip returned by the existence argument can therefore be used without choosing a new phase.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Moser

open Trace Coarse Evolution Frenet


variable {m : Fn} {I : Set ℝ} {Y : Family} {P : ℝ → ℝ}
variable {ρ D t u L : ℝ} {a k K θ : Scalar}

theorem frame_unique {a b p q x y : ℝ} (hu : x^2+y^2=1)
    (hx : a*x-b*y=p*x-q*y) (hy : a*y+b*x=p*y+q*x) : a=p ∧ b=q := by
  constructor
  · linear_combination x*hx+y*hy-(a-p)*hu
  · linear_combination -y*hx+x*hy-(b-q)*hu

theorem chart_speed (hc : Coefficient m D) (h : Classical I Y)
    (g : ShorteningLaw m I Y P) (ht : t ∈ I) (ho : I ∈ 𝓝 t)
    (ha : Moving (chart m P (coordinates P Y) θ) (width P) a k t u) :
    a t u = slip m P Y t u ∧ k t u = curvature m P Y t u := by
  have h₀ := ha.ux.self_of_nhds
  have h₁ := ha.uy.self_of_nhds
  have h₂ := ha.tx.self_of_nhds
  have h₃ := ha.ty.self_of_nhds
  change (chart m P (coordinates P Y) θ).scale t u * U (axis P Y 0) t u = width P t * Real.cos (θ t u) at h₀
  change (chart m P (coordinates P Y) θ).scale t u * U (axis P Y 1) t u = width P t * Real.sin (θ t u) at h₁
  change (chart m P (coordinates P Y) θ).scale t u * T (axis P Y 0) t u = a t u*Real.cos (θ t u)-k t u*Real.sin (θ t u) at h₂
  change (chart m P (coordinates P Y) θ).scale t u * T (axis P Y 1) t u = a t u*Real.sin (θ t u)+k t u*Real.cos (θ t u) at h₃
  rw [chart_scale g ht,axis_U h g ht,scale_tangent g ht] at h₀ h₁
  have h₄ := mul_left_cancel₀ ha.wp.ne' h₀
  have h₅ := mul_left_cancel₀ ha.wp.ne' h₁
  rw [chart_scale g ht,axis_T h g ht ho,← h₄,← h₅] at h₂ h₃
  obtain ⟨hx,hy⟩ := scale_velocity hc g ht u
  exact frame_unique (norm_components (unit_dir hc g ht u))
    (h₂.symm.trans hx) (h₃.symm.trans hy)

theorem recover_fields (hc : Coefficient m D) (h : Classical I Y)
    (g : ShorteningLaw m I Y P) (ht : t ∈ I) (ho : I ∈ 𝓝 t)
    (ha : AngleStrip m ρ P (coordinates P Y) L a k K) (ht' : t ∈ Ioc 0 L) :
    a t = slip m P Y t ∧ k t = curvature m P Y t ∧ K t = ambient m Y t := by
  have he (u : ℝ) : a t u = slip m P Y t u ∧ k t u = curvature m P Y t u ∧
      K t u = ambient m Y t u := by
    obtain ⟨φ,hφ,hK⟩ := ha.charts t ht' u
    obtain ⟨h₁,h₂⟩ := chart_speed hc h g ht ho hφ.here
    exact ⟨h₁,h₂,hK.symm.trans (chart_gaussian g ht u φ)⟩
  exact ⟨funext (fun u ↦ (he u).1),funext (fun u ↦ (he u).2.1),
    funext (fun u ↦ (he u).2.2)⟩

theorem slip_period (h : Classical I Y) (g : ShorteningLaw m I Y P)
    (ht : t ∈ I) (ho : I ∈ 𝓝 t) : Function.Periodic (slip m P Y t) 1 := by
  intro u
  rw [slip,slip,(h.embedded _ ht).periodic u,direction_periodic h ht m P u,
    velocity_periodic h ht ho u]

#print axioms frame_unique
#print axioms chart_speed
#print axioms recover_fields
#print axioms slip_period

end Helmholtz.Concentration.Shortening.Rounding.Moser
end
