import InitialCircle

/-!
Lemma 2.1. A canonical initial circle suffices. The remaining smooth
geometric construction must provide local conformal gauges and the
normal-speed motion, but the two curvature bounds, the life estimate,
positive Hessian, arrival inverse and all approximation tolerances
are not specified by that construction.
-/
noncomputable section
open Set Filter
open scoped Real Topology ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening.Frenet
namespace Helmholtz.Concentration.Shortening.Rounding

structure AngleStrip (n : Fn) (ρ : ℝ) (P : ℝ → ℝ) (X : Family) (L : ℝ)
    (a k K : Scalar) : Prop where
  joint : Continuous (unpair k)
  ambient : Continuous (unpair K)
  periodic : ∀ t ∈ Icc 0 L, Function.Periodic (k t) 1
  timeCont : ∀ y ∈ Icc 0 1, Continuous (fun s => T k s y)
  spaceCont : ∀ t ∈ Icc 0 L, Continuous (U (U k) t)
  differentiable : ∀ s ∈ Ioc 0 L, ∀ y, DifferentiableAt ℝ (k s) y
  twice : ∀ s ∈ Ioc 0 L, ∀ y, DifferentiableAt ℝ (U k s) y
  charts : ∀ s ∈ Ioc 0 L, ∀ y : ℝ, ∃ θ : Scalar,
    Arc (chart n P X θ) (width P) a k s y ∧ (chart n P X θ).gaussian s y = K s y
  initial : ∀ y ∈ Icc 0 1, k 0 y = curvature0 n ρ y

structure ShrinkingCircle (n : Fn) (ρ : ℝ) (D : Domains) (p : Plane) (E : ℝ)
    (P : ℝ → ℝ) (X q : Family) : Prop where
  start : D 0 = Metric.closedBall (0:Plane) ρ
  trace0 : ∀ y, X 0 (P 0*y) = circle ρ y
  period0 : P 0 = length0 n ρ
  nested : Nested D p E
  trace : Swept D E X
  smooth : ∀ t ∈ Ioo 0 E, ∀ u, ContDiffAt ℝ 2 (material P X) (t,u)
  motion : ∀ t ∈ Ioo 0 E, ∃ F V W, Motion n ρ P X q t F V W
  length : ContinuousOn P (Ico 0 E)
  regular : ∀ t ∈ Ioo 0 E, ∃ a k K, AngleStrip n ρ P X t a k K

/-- Open C work, including classical existence hypotheses, normalization
of the material angle, embeddedness, nesting and the extinction scenario.
This is not registered as a literature result. -/
def CircleExistence (C ρ : ℝ) : Prop :=
  ∀ n : Fn, ContDiff ℝ ∞ n → Coefficient n C → flatOutside n ρ → leaves n ρ →
    ∃ (D : Domains) (p : Plane) (E : ℝ) (P : ℝ → ℝ) (X q : Family),
      ShrinkingCircle n ρ D p E P X q

variable {n m : Fn} {C R ρ : ℝ}

theorem AngleStrip.to_slab {P : ℝ → ℝ} {X : Family} {L : ℝ} {a k K : Scalar}
    (g : AngleStrip n ρ P X L a k K) (hn : Coefficient n C) (hf : flatOutside n ρ)
    (hρ : 0 < ρ) :
    Slab n P X L a k K ∧ ∀ y ∈ Icc 0 1, 1/ρ ≤ k 0 y := by
  have hi (y : ℝ) (hy : y ∈ Icc 0 1) : k 0 y = 1/ρ :=
    (g.initial y hy).trans (curvature_initial hn hf hρ y)
  refine ⟨⟨g.joint,g.ambient,g.periodic,g.timeCont,g.spaceCont,g.differentiable,
    g.twice,g.charts,?_⟩,fun y hy => (hi y hy).ge⟩
  intro y hy
  rw [hi y hy]
  positivity

theorem CircleExistence.classical {S : Set Plane} (h : CircleExistence C ρ)
    (hρ : 0 < ρ) (hs : S ⊆ Metric.ball (0:Plane) ρ) :
    ClassicalFlow S C ρ (π*ρ) (1/ρ) := by
  intro n hs' hn hf hl
  obtain ⟨D,p,E,P,X,q,g⟩ := h n hs' hn hf hl
  have ho : S ⊆ interior (D 0) := by
    rw [g.start]
    exact hs.trans (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball)
  have hu (t : ℝ) (ht : t ∈ Ioo 0 E) :
      ∃ a k K, Slab n P X t a k K ∧ ∀ y ∈ Icc 0 1, 1/ρ ≤ k 0 y := by
    obtain ⟨a,k,K,h₀⟩ := g.regular t ht
    exact ⟨a,k,K,h₀.to_slab hn hf hρ⟩
  have hr : SmoothFlow n D p ρ E P X q := by
    refine ⟨g.nested,g.trace,g.smooth,g.motion,?_⟩
    intro t ht
    obtain ⟨a,k,K,h₀,_⟩ := hu t ht
    exact ⟨a,k,K,h₀⟩
  refine ⟨D,p,E,P,X,q,ho,hr,g.length,?_,hu⟩
  rw [g.period0,length_initial hn hf hρ]
  exact ⟨by positivity,le_rfl⟩

/-- A pointwise result for any nontrapping rough coefficient. The
radius of the initial circle may be chosen after the compact target. -/
theorem circle_reduction {S : Set Plane} (hs : IsCompact S) (hs' : S.Nontrivial)
    (ho : S ⊆ Metric.ball (0:Plane) ρ) (hm : Coefficient m C)
    (hf : flatOutside m R) (hl : leaves m R) (hr : R < ρ) (hρ : 0 < ρ)
    (hi : LocalInverse) (hg : CircleExistence C ρ) :
    ∃ (F : Fn) (d : ℝ), 0 < d ∧ ∀ x ∈ S, Positive m F d x :=
  from_classical hs hs' hm hf hl hr (by positivity) (by positivity) hi (hg.classical hρ ho)

#print axioms AngleStrip.to_slab
#print axioms CircleExistence.classical
#print axioms circle_reduction

end Helmholtz.Concentration.Shortening.Rounding
end
