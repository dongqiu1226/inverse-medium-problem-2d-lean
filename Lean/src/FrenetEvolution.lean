import FrenetChart

/-!
Appendix A. The scalar parabolic equation is derived here from
local angle charts, the material and tangential velocities and the
mixed derivative identities. No time derivative of curvature is
postulated as an independent geometric formula.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace Helmholtz.Concentration.Shortening.Frenet

variable {g : Chart} {w : ℝ → ℝ} {a k : Scalar} {t u : ℝ}

theorem Moving.commutator (h : Moving g w a k t u) :
    T g.ω t u - U g.β t u = g.gaussian t u * w t * k t u := by
  have ht₁ := Chart.time_eval (g := g) h.x.c1 h.y.c1 h.metric.first
  have ht₂ := Chart.time_eval (g := g) h.x.c1 h.y.c1 h.metric.second
  have hu₁ := Chart.spatial_eval (g := g) h.x.c1 h.y.c1 h.metric.first
  have hu₂ := Chart.spatial_eval (g := g) h.x.c1 h.y.c1 h.metric.second
  have ht := (ht₁.mul h.y.second.first).sub (ht₂.mul h.x.second.first)
  have hu := (hu₁.mul h.y.first.second).sub (hu₂.mul h.x.first.second)
  have hm : g.eval (U (T g.«λ₀»)) t u = g.eval (T (U g.«λ₀»)) t u := h.metric.commute
  have hs := ht.deriv
  have he := hu.deriv
  simp only [directional,hm] at hs he
  rw [h.x.commute,h.y.commute] at he
  have hc := h.frame.curvature_commutator (g.eval (T g.«λ₀») t u)
    (g.eval (U g.«λ₀») t u) (g.eval (T (T g.«λ₀»)) t u)
    (g.eval (T (U g.«λ₀»)) t u) (g.eval (U (U g.«λ₀»)) t u)
    (T (U g.X) t u) (T (U g.Y) t u)
  exact (congrArg₂ (fun r s : ℝ => r-s) hs he).trans hc

/-- Only local neighborhoods of the material point are used. -/
structure Arc (g : Chart) (w : ℝ → ℝ) (a k : Scalar) (t u : ℝ) : Prop where
  space : ∀ᶠ y in 𝓝 u, Moving g w a k t y
  time : ∀ᶠ s in 𝓝 t, U g.θ s u + g.ω s u = w s * k s u
  second : DifferentiableAt ℝ (U k t) u

theorem Arc.here (p : Arc g w a k t u) : Moving g w a k t u :=
  p.space.self_of_nhds

theorem Arc.time_identity (p : Arc g w a k t u) :
    T (U g.θ) t u + T g.ω t u = deriv w t*k t u + w t*T k t u := by
  have h := p.here
  have ht := ((Chart.time_eval (g := g) h.x.c1 h.y.c1 h.metric.first).mul
    h.y.second.first).sub ((Chart.time_eval (g := g) h.x.c1 h.y.c1 h.metric.second).mul
      h.x.second.first)
  have hw : HasDerivAt (fun s => g.ω s u) (T g.ω t u) t :=
    ht.differentiableAt.hasDerivAt
  exact ((h.theta.second.first.add hw).congr_of_eventuallyEq (Filter.EventuallyEq.symm p.time)).unique
    (h.dw.hasDerivAt.mul h.dk.first)

theorem Arc.space_identity (p : Arc g w a k t u) :
    T (U g.θ) t u + U g.β t u = U (U k) t u / w t +
      (U a t u*k t u+a t u*U k t u) := by
  have h := p.here
  have hu := ((Chart.spatial_eval (g := g) h.x.c1 h.y.c1 h.metric.first).mul
    h.y.first.second).sub ((Chart.spatial_eval (g := g) h.x.c1 h.y.c1 h.metric.second).mul
      h.x.first.second)
  have hb : HasDerivAt (g.β t) (U g.β t u) u := hu.differentiableAt.hasDerivAt
  have he : (fun y => T g.θ t y + g.β t y) =ᶠ[𝓝 u]
      fun y => U k t y / w t + a t y*k t y :=
    p.space.mono fun _ h' => h'.angular_velocity.2
  have hkk : HasDerivAt (U k t) (U (U k) t u) u := p.second.hasDerivAt
  rw [← h.theta.commute]
  exact ((h.theta.first.second.add hb).congr_of_eventuallyEq he.symm).unique
    ((hkk.div_const (w t)).add (h.da.second.mul h.dk.second))

/-- The sign of Gaussian curvature corresponds to K = -exp(-2λ) Δλ.
The diffusion coefficient is w⁻² because u has period one. -/
theorem Arc.evolution (p : Arc g w a k t u) :
    T k t u = (1/(w t)^2)*U (U k) t u + (a t u/w t)*U k t u +
      (g.gaussian t u + k t u ^ 2)*k t u :=
  evolve p.here.wp p.here.angular_velocity.1 p.time_identity p.space_identity
    p.here.commutator

def coefficient (w : ℝ → ℝ) : Scalar := fun s _ => 1/(w s)^2
def drift (w : ℝ → ℝ) (a : Scalar) : Scalar := fun s y => a s y / w s

/-- Smoothness hypotheses are only used for the smooth flow. A
chart can be chosen independently at every space-time point. -/
structure RegularCylinder (L : ℝ) (w : ℝ → ℝ) (a k K : Scalar) : Prop where
  joint : Continuous (unpair k)
  ambient : Continuous (unpair K)
  periodic : ∀ s ∈ Icc 0 L, Function.Periodic (k s) 1
  timeCont : ∀ y ∈ Icc 0 1, Continuous (fun s => T k s y)
  spaceCont : ∀ s ∈ Icc 0 L, Continuous (U (U k) s)
  differentiable : ∀ s ∈ Ioc 0 L, ∀ y, DifferentiableAt ℝ (k s) y
  twice : ∀ s ∈ Ioc 0 L, ∀ y, DifferentiableAt ℝ (U k s) y
  charts : ∀ s ∈ Ioc 0 L, ∀ y ∈ Icc 0 1, ∃ g : Chart,
    Arc g w a k s y ∧ g.gaussian s y = K s y

variable {L : ℝ} {K : Scalar}

theorem RegularCylinder.heat (p : RegularCylinder L w a k K) :
    Heat L k (T k) (U k) (U (U k)) (coefficient w) (drift w a) K := by
  refine ⟨p.joint,p.ambient,p.periodic,p.timeCont,p.spaceCont,?_,?_,?_,?_,?_⟩
  · intro s hs y hy
    obtain ⟨g,hg,_⟩ := p.charts s hs y hy
    exact hg.here.dk.first
  · exact fun s hs y => (p.differentiable s hs y).hasDerivAt
  · exact fun s hs y => (p.twice s hs y).hasDerivAt
  · intro s _ y _
    exact div_nonneg zero_le_one (sq_nonneg _)
  · intro s hs y hy
    obtain ⟨g,hg,hK⟩ := p.charts s hs y hy
    rw [← hK]
    exact hg.evolution

theorem RegularCylinder.curvature_lower (p : RegularCylinder L w a k K) (ht : 0 ≤ L)
    {c B : ℝ} (hc : 0 < c) (hi : ∀ x ∈ Icc 0 1, c ≤ k 0 x)
    (hk : ∀ z ∈ cylinder L, -B ≤ K z.1 z.2) :
    ∀ z ∈ cylinder L, c*Real.exp (-B*z.1) ≤ k z.1 z.2 :=
  p.heat.lower ht hc hi hk

#print axioms Moving.commutator
#print axioms Arc.here
#print axioms Arc.time_identity
#print axioms Arc.space_identity
#print axioms Arc.evolution
#print axioms RegularCylinder.heat
#print axioms RegularCylinder.curvature_lower

end Helmholtz.Concentration.Shortening.Frenet
end
