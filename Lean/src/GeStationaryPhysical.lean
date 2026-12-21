import GeStationaryNormalPair
import GeRigidPhysical

/-!
Lemma 5.7, lines 1721–1729 and 1848–1913. Classification C.
The phase is the disk infimum in the given medium. A single j
defines the leading amplitude from y to x and the normal transform
at x,z. The right-hand side uses the actual H^{-1/2} norm model
and the same P_c for both inequalities.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary.Polar
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple.OpticalVariation (distance)
open Helmholtz.Simple.PhaseLift.Single (boundaryPoint)

def physical (b : ℝ) (n : Medium) (j : RayForms.Kernel)
    (correction cosine : RealEdge) (ends : Endpoints) : Optics where
  travel := fun x s ↦ distance b x (boundaryPoint b s) n.n
  fromBoundary := fun x s ↦ j (boundaryPoint b s) x
  correction := correction
  cosine := cosine
  jacobi := Function.uncurry j
  endpoint := ends

variable {S : Set Medium} {b : ℝ} {u : Rays} {τ : ExitTimes}
  {J : Medium → Contrast → InData b}

/-- Paper, Lemma 5.7. The two preceding estimates remain explicit.
M may be any almost-everywhere upper bound on the magnitude of v. -/
theorem stationary_physical {R A c δ : ℝ} (hr : 1 < R) (hb : R < b)
    (hc : 0 < c) (hd : 0 < δ) (hin : RayInput S b u τ J) :
    ∃ T : ℝ, 0 < T ∧ ∀ C : ℝ, 0 ≤ C →
    ∃ D : ℝ, 0 < D ∧ ∀ n ∈ S, ∀ (Q : Entry) (P : Center),
      PullbackNull b Q → Through n τ Q P → Santalo n b u τ Q → EntranceLaw n b u →
      ∀ (j : RayForms.Kernel) (correction cosine : RealEdge) (ends : Endpoints),
      let F := physical b n j correction cosine ends
      F.Regular R A → PeriodicOptics F R (arclength b) →
      Geometry F R c → PolarLaw n u τ Q P j → Oriented F n b u τ Q P →
      ∀ k : ℝ, 1 ≤ k →
      FinitePhase F (patch (arclength b) δ) R (arclength b) k T C →
      ∀ v : Contrast, Supported v →
      let Z₀ := observed F R (arclength b) k v
      negativeHalf v ≤ D*(Z₀+k^(-(1/2:ℝ))*‖v‖) ∧
      ∀ M : ℝ, 0 ≤ M → (∀ᵐ x ∂(volume : Measure Plane), |v x| ≤ M) →
        ∀ g : Scalar, ContDiff ℝ ∞ g → tsupport g ⊆ ball (0:Plane) R →
          |∫ x : Plane, (∫ z : Plane, (2/j x z)*v z)*g x| ≤
            D*Z₀*Real.sqrt (testRiesz g)+D*k⁻¹*M*(∫ x, |g x|) := by
  obtain ⟨T,hT,h₀⟩ := stationary_original (A := A) hr hb hc hd hin
  refine ⟨T,hT,?_⟩
  intro C hC
  obtain ⟨D,hD,h₁⟩ := h₀ C hC
  refine ⟨D,hD,?_⟩
  intro n hn Q P hq hp hs he j r μ ends
  let F := physical b n j r μ ends
  dsimp only
  intro h hw hg hl ho k hk h₅ v hv
  obtain ⟨ha,ht⟩ := h₁ n hn Q P hq hp hs he F h hw hg hl ho k hk h₅ v hv
  refine ⟨ha,?_⟩
  intro M hM hLimit g hcont hsup
  have hcompact : HasCompactSupport g :=
    (isCompact_closedBall (0:Plane) R).of_isClosed_subset
      (isClosed_tsupport g) (hsup.trans ball_subset_closedBall)
  have htest := ht M hM hLimit g hcont.continuous hcompact
  rw [test_pairing hr hg hv hLimit hcont.continuous hcompact hsup,riesz_whole hsup] at htest
  exact htest

#print axioms stationary_physical
end Helmholtz.Paper.Stationary.Polar
end
