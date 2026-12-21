import HourFDomain

noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)
open Helmholtz.Instability.Sphere

/-! General round-surface calculus. Both the chart and the time
horizon are variable. No amplitudes, patch labels, half turns, parity
phases, sources or test fields occur in the calculus hypotheses. -/

def inverseIndex (M : Model ℂ) (h : M.Background) : C(ℂ,ℝ) :=
  ⟨fun z => (1 + M.r z)⁻¹, (continuous_const.add M.sr.continuous).inv₀
    (fun z => ne_of_gt (by change 0 < 1 + M.r z; linarith [(h.range z).1]))⟩

def physicalLap (M : Model ℂ) (h : M.Background) (k : ℝ) (v w : Waves area) :=
  (k:ℂ)^2 • spatial (inverseIndex M h) (w+v)

def Confined (D : Set ℂ) (v : Waves area) :=
  ∃ K : Set ℂ, IsCompact K ∧ K ⊆ D ∧
    ∀ᵐ x ∂area, coordinates x ∉ K → v x = 0

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Coordinate restriction, extension by zero, and the standard graph of
the spherical Laplacian in the spherical harmonics basis. -/
structure Atlas (S : SphereChart E) (M : Model ℂ) (bg : M.Background) («λ₀» : ℝ)
    (D : Set ℂ) (f : ℂ → Triple) where
  lift : Waves area →L[ℂ] E
  read : E →L[ℂ] Waves area
  restriction : ∀ u, ∀ᵐ x ∂area, coordinates x ∈ D → read (lift u) x = u x
  antipodal : ∀ τ : ℂ → ℂ, Isometry τ → ∀ u, ∀ᵐ x ∂area, coordinates x ∈ D →
    τ (coordinates x) ∈ D → f (τ (coordinates x)) = -f (coordinates x) →
    read (S.P (lift u)) x = extendDisk u (τ (coordinates x))
  unitary : ∀ s, ∀ w, ‖S.U s w‖ = ‖w‖
  square : ∀ (κ : ℝ), 0 < κ → ∀ v w : Waves area, Confined D v → Confined D w →
    (∀ φ : SmoothPlane, inner ℂ (freeTrace κ⁻¹ φ) v = inner ℂ (projectSmooth φ) w) →
    ∃ d e, Graph S.D (lift v) d ∧ Graph S.D d e ∧
      SpectralSquare «λ₀» (lift v) e (lift (physicalLap M bg κ v w)) ∧
      ‖d‖ ≤ 2 * ‖e‖

def Backwards (M : Model ℂ) (lee : LeeFlow (Phase ℂ)) («λ₀» : ℝ)
    (G : Set ℂ) (H : Set (ℂ × ℂ)) (T : ℝ) : Prop :=
  ∀ x ∈ H, M.Char x ∧ ∃ s : ℝ, 0 < s ∧ opticalTime M lee «λ₀» (reverseP x) s = T ∧
    ∀ t ∈ Icc 0 s, (M.frozen lee 1 0 t (reverseP x)).1 ∈ G

/-- A sufficient hypothesis for ellipticity at fibre infinity on K.
A Euclidean isometry is permitted before taking local representatives. -/
def LocalSolution (M : Model ℂ) (K : Set ℂ) (t : ℕ → ℝ) (v : ℕ → Waves area) : Prop :=
  ∃ (u : ℕ → Waves area) (τ : ℂ → ℂ) (G U : Set ℂ), Isometry τ ∧ IsOpen G ∧
    G ⊆ Metric.ball (0:ℂ) 4 ∧ Quasimode M G t u ∧ IsOpen U ∧ K ⊆ U ∧ MapsTo τ U G ∧
    ∀ m, ∀ᵐ x ∂area, coordinates x ∈ U → v m x = extendDisk (u m) (τ (coordinates x))

abbrev Family (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  ℕ → E →L[ℂ] E

def Captures (A : Op ℂ LocalOp) (M : Model ℂ) (t : ℕ → ℝ)
    (K : Set ℂ) (H : Set (ℂ × ℂ)) (read : E →L[ℂ] Waves area)
    (T C : Family E) : Prop :=
  ∀ w : ℕ → E, Moderate t w → LocalSolution M K t (fun n => read (w n)) →
    (∀ x ∈ WF A t (fun n => read (w n)), x.1 ∈ K → x ∈ H) →
    ∀ R : ℕ → Read, Moderate t R → (∀ n, Observes K (R n)) →
    Negligible t (fun n => R n (read (w n) - read (T n (C n (w n)))))

def SupportedInside (G : Set ℂ) (t : ℕ → ℝ) (lift : Waves area →L[ℂ] E)
    (B : Family E) : Prop :=
  ∀ g : ℕ → Waves area, Moderate t g → RapidOn G t g →
    Negligible t (fun n => B n (lift (g n)))

/-- Zworski 8, 11, 12 and 14. Nested microlocal cutoffs for an
arbitrary compact piece of a characteristic set and finite time.
The elliptic estimate is on the graph of D and applies to arbitrary
inputs. The off-support bound is in operator norm. -/
structure RoundCalculus (A : Op ℂ LocalOp) (S : SphereChart E) (M : Model ℂ)
    («λ₀» : ℝ) (D : Set ℂ) (lift : Waves area →L[ℂ] E) (read : E →L[ℂ] Waves area) : Prop where
  cutoffs : ∀ (lee : LeeFlow (Phase ℂ)) (G K : Set ℂ) (H : Set (ℂ × ℂ)) (T : ℝ),
    IsOpen G → G ⊆ D → IsCompact K → K ⊆ G → IsCompact H →
    (∀ x ∈ H, x.1 ∈ K) → 0 < T → Backwards M lee «λ₀» G H T →
    ∀ k : ℕ → ℝ, (∀ m, 1 ≤ k m) → StrictAnti (scale k) → Tendsto (scale k) atTop (𝓝 0) →
    ∃ (C B B' J : Family E) (L ε η : ℕ → ℝ),
      (∀ m, FiniteWindow S (C m)) ∧ Moderate (scale k) C ∧ Moderate (scale k) J ∧
      Captures A M (scale k) K H read J C ∧ SupportedInside G (scale k) lift B' ∧
      Moderate (scale k) L ∧ Negligible (scale k) ε ∧
      (∀ m, Elliptic S.D (B m) (B' m) (parameter «λ₀» (k m)) (L m) (ε m)) ∧
      Negligible (scale k) η ∧ (∀ m, 0 ≤ η m) ∧
      ∀ m, ∀ s ∈ Icc 0 T, ∀ v, ‖J m (S.U s (C m (v - B m v)))‖ ≤ η m * ‖v‖

def PreparedRound (A : Op ℂ LocalOp) (S : SphereChart E) : Prop :=
  ∀ (M : Model ℂ) (bg : M.Background) («λ₀» : ℝ) (D : Set ℂ) (f : ℂ → Triple),
    D ⊆ Metric.closedBall (0:ℂ) 2 → IsRound M «λ₀» D f →
    ∃ a : Atlas S M bg «λ₀» D f, RoundCalculus A S M «λ₀» D a.lift a.read

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
