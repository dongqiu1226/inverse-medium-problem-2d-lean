import CnTerminal
import BentLine

/-!
Appendix A, lines 2726–2738. Independent classical inputs. The geometric
theorem is stated for arbitrary smooth embedded closed curves in an
arbitrary smooth conformal surface equal to the Euclidean plane at infinity.
It makes no assumption on trapping and has no conclusion concerning
nested domains, a definite lifetime, convex functions or uniform bounds.

Reference to check in the original publication: Matthew A. Grayson,
Shortening embedded curves, Ann. of Math. 129 (1989), 71–111,
https://doi.org/10.2307/1971486. The Euclidean-end formulation and the
constant-speed parametrization are to be checked separately. No axiom
or unconditional instance of the two statements is introduced.
-/
noncomputable section
open Filter Set
open scoped Topology ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Evolution

def joint (Y : Family) (z : ℝ × ℝ) : Plane := Y z.1 z.2
def tangent (Y : Family) (t u : ℝ) := deriv (Y t) u
def velocityAt (Y : Family) (t u : ℝ) := deriv (fun s => Y s u) t

/-- A regular embedding of the unit period circle. -/
structure Embedded (γ : ℝ → Plane) : Prop where
  smooth : ContDiff ℝ ∞ γ
  periodic : Function.Periodic γ 1
  regular : ∀ u, 0 < ‖deriv γ u‖
  simple : Set.InjOn γ (Ico 0 1)

/-- Smooth family in ordinary coordinates including the right initial
endpoint. At time zero the maps may be extended off the physical half
line. The coordinate derivative identities describe the C∞ regularity
and do not prescribe an evolution equation. -/
structure Classical (I : Set ℝ) (Y : Family) : Prop where
  embedded : ∀ t ∈ I, Embedded (Y t)
  smooth : ∀ t ∈ I, ∀ u, ContDiffAt ℝ ∞ (joint Y) (t,u)
  tangent : ∀ t ∈ I, ∀ u, ContDiffAt ℝ ∞ (joint (Evolution.tangent Y)) (t,u)
  velocity : ∀ t ∈ I, ∀ u, ContDiffAt ℝ ∞ (joint (velocityAt Y)) (t,u)
  mixed : ∀ t ∈ I, ∀ u, deriv (fun s => Evolution.tangent Y s u) t =
    deriv (velocityAt Y t) u

def naturalCurvature (m : Fn) (Y : Family) (P : ℝ → ℝ) (t u : ℝ) :=
  (1/(2*P t)^2) •
    (deriv (tangent Y t) u - Mollify.acceleration m (Y t u) (tangent Y t u))

/-- The invariant normal-velocity condition in constant metric speed
coordinates. Arbitrary tangential relabeling is allowed. The period of
the label is one and the metric speed is 2P. -/
structure ShorteningLaw (m : Fn) (I : Set ℝ) (Y : Family) (P : ℝ → ℝ) : Prop where
  positive : ∀ t ∈ I, 0 < P t
  smooth : ∀ t ∈ I, ContDiffAt ℝ ∞ P t
  unit : ∀ t ∈ I, ∀ u, m (Y t u)*‖tangent Y t u‖^2 = (2*P t)^2
  normal : ∀ t ∈ I, ∀ u, ∃ lam : ℝ,
    velocityAt Y t u = naturalCurvature m Y P t u + lam • tangent Y t u

/-- An immortal flow is an allowed alternative. Only the bounded
finite-time case uses the classical shrinking-singularity theorem.
The diameter is estimated in plane coordinates. -/
def Maximal (I : Set ℝ) (Y : Family) :=
  I = Ici 0 ∨ ∃ E : ℝ, 0 < E ∧ I = Ico 0 E ∧
    ((∃ B : ℝ, ∀ t ∈ I, ∀ u, ‖Y t u‖ ≤ B) → smallDiameter Y E)

/-- B candidate with an explicit remaining audit of the surface
hypotheses and parametrization. No technical step of the nontrapping
argument is built into this external statement. -/
def SurfaceTheorem : Prop :=
  ∀ m : Fn, ContDiff ℝ ∞ m → (∀ x, 0 < m x) → (∃ r : ℝ, flatOutside m r) →
    ∀ γ : ℝ → Plane, Embedded γ → ∀ L : ℝ, 0 < L →
    (∀ u, m (γ u)*‖deriv γ u‖^2 = (2*L)^2) →
    ∃ (I : Set ℝ) (Y : Family) (P : ℝ → ℝ), Running I ∧ Y 0 = γ ∧
      Classical I Y ∧ ShorteningLaw m I Y P ∧ Maximal I Y

/-- Independent Jordan separation and signed tubular-neighborhood
input for any smoothly embedded planar family. No curvature law. -/
def SignedCollar : Prop :=
  ∀ (I : Set ℝ) (Y : Family), Running I → Classical I Y → ∃ φ, Defining I Y φ

variable {Y : Family} {I : Set ℝ} {P : ℝ → ℝ} {m : Fn} {t : ℝ}

theorem time_chart {f : Family} {t u : ℝ}
    (h : ContDiffAt ℝ ∞ (joint f) (t,u)) :
    ContDiffAt ℝ ∞ (fun s => f s u) t :=
  h.comp t (contDiffAt_id.prodMk contDiffAt_const)

theorem space_chart {f : Family} {t u : ℝ}
    (h : ContDiffAt ℝ ∞ (joint f) (t,u)) :
    ContDiffAt ℝ ∞ (f t) u :=
  h.comp u (contDiffAt_const.prodMk contDiffAt_id)

theorem Classical.immersed (h : Classical I Y) : Immersed I Y := by
  refine ⟨?_,fun t ht => (h.embedded t ht).regular,?_,?_⟩
  · intro t ht u
    exact (space_chart (h.smooth t ht u)).differentiableAt (by norm_num)
  · exact fun t ht u => (time_chart (h.smooth t ht u)).continuousAt
  · exact fun t ht u => (time_chart (h.tangent t ht u)).continuousAt

theorem Classical.speed (h : Classical I Y) (ht : t ∈ I) (u : ℝ) :
    HasDerivAt (fun s => Y s u) (velocityAt Y t u) t :=
  ((time_chart (h.smooth t ht u)).differentiableAt (by norm_num)).hasDerivAt

theorem Classical.along (h : Classical I Y) (ht : t ∈ I) (u : ℝ) :
    HasDerivAt (Y t) (Helmholtz.Concentration.Shortening.Rounding.Evolution.tangent Y t u) u :=
  (h.immersed.diff t ht u).hasDerivAt

theorem Classical.twice (h : Classical I Y) (ht : t ∈ I) (u : ℝ) :
    HasDerivAt (Helmholtz.Concentration.Shortening.Rounding.Evolution.tangent Y t) (deriv (Helmholtz.Concentration.Shortening.Rounding.Evolution.tangent Y t) u) u :=
  ((space_chart (h.tangent t ht u)).differentiableAt (by norm_num)).hasDerivAt

theorem Classical.commute (h : Classical I Y) (ht : t ∈ I) (u : ℝ) :
    HasDerivAt (fun s => Helmholtz.Concentration.Shortening.Rounding.Evolution.tangent Y s u) (deriv (velocityAt Y t) u) t := by
  rw [← h.mixed t ht u]
  exact ((time_chart (h.tangent t ht u)).differentiableAt (by norm_num)).hasDerivAt

theorem ShorteningLaw.initial (h : ShorteningLaw m I Y P) (ht : 0 ∈ I)
    {L : ℝ} (hl : 0 < L)
    (hi : ∀ u, m (Y 0 u)*‖deriv (Y 0) u‖^2 = (2*L)^2) : P 0 = L := by
  have he := (h.unit 0 ht 0).symm.trans (hi 0)
  have hp := h.positive 0 ht
  linarith [(sq_eq_sq₀ (by positivity : 0 ≤ 2*P 0) (by positivity : 0 ≤ 2*L)).mp he]

#print axioms ShorteningLaw
#print axioms time_chart
#print axioms space_chart
#print axioms Classical.immersed
#print axioms Classical.speed
#print axioms Classical.along
#print axioms Classical.twice
#print axioms Classical.commute
#print axioms ShorteningLaw.initial

end Helmholtz.Concentration.Shortening.Rounding.Evolution
end
