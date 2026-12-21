import HourFFunctional

noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)
open Helmholtz.Instability.Sphere

/-! Independent forms of the external microlocal tools used in the
proof. The symbols are tested through their microsupport and the open
region where they equal one to all orders. The spectral rule uses a
specified multiplier of hD. In particular no input synchronizes target
cutoffs and backward cutoffs for this problem. -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

structure MicrolocalClass (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  admissible : Family E → Prop
  support : Family E → Set PhasePt
  core : Family E → Set PhasePt

/-- Compact phase-space cutoffs and the order-zero norm theorem. -/
structure CutoffLaws (M : Model ℂ) (D : Set ℂ) (k : ℕ → ℝ) (Ψ : MicrolocalClass E) : Prop where
  core_support : ∀ Q, Ψ.admissible Q → Ψ.core Q ⊆ Ψ.support Q
  core_open : ∀ Q, Ψ.admissible Q → IsOpen (Ψ.core Q)
  bounded : ∀ Q, Ψ.admissible Q → Moderate (scale k) Q
  cutoff : ∀ K U : Set PhasePt, IsCompact K → IsOpen U → K ⊆ U → U ⊆ phaseOpen M D →
    ∃ Q, Ψ.admissible Q ∧ K ⊆ Ψ.core Q ∧ Ψ.support Q ⊆ U

/-- Smooth functional calculus and composition. If the multiplier
equals one near the energy, composition preserves the core there. -/
def FunctionalLaw (S : SphereChart E) (M : Model ℂ) («λ₀» : ℝ)
    (k : ℕ → ℝ) (Ψ : MicrolocalClass E) : Prop :=
  ∀ C, Band S «λ₀» k C → ∀ J, Ψ.admissible J →
    Ψ.admissible (fun n => (J n).comp (C n)) ∧
    ∀ x ∈ Ψ.core J, M.Char x → x ∈ Ψ.core (fun n => (J n).comp (C n))

/-- Pseudolocality with a spatial support margin. -/
def LocalityLaw (D : Set ℂ) (k : ℕ → ℝ)
    (read : E →L[ℂ] Waves area) (Ψ : MicrolocalClass E) : Prop :=
  ∀ U : Set ℂ, IsOpen U → U ⊆ D → ∀ Q, Ψ.admissible Q →
    (∀ x ∈ Ψ.support Q, x.1 ∈ U) → ∀ w : ℕ → E, Moderate (scale k) w →
      RapidOn U (scale k) (fun m => read (w m)) →
      Negligible (scale k) (fun m => Q m (w m))

/-- Compact microlocal localization of a local solution. This uses
ellipticity at fibre infinity, so a finite wavefront test on an
arbitrary sequence of L² functions would be insufficient. -/
def LocalizationLaw (A : Op ℂ LocalOp) (M : Model ℂ) (D : Set ℂ)
    (k : ℕ → ℝ) (read : E →L[ℂ] Waves area) (Ψ : MicrolocalClass E) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ D → ∀ Q, Ψ.admissible Q →
    ∀ w : ℕ → E, Moderate (scale k) w → LocalSolution M K (scale k) (fun n => read (w n)) →
    (∀ x ∈ WF A (scale k) (fun n => read (w n)), x.1 ∈ K → x ∈ Ψ.core Q) →
    ∃ φ : C(ℂ,ℝ), (∀ z ∈ K, φ z = 1) ∧
      Negligible (scale k) (fun n => spatial φ (read (w n - Q n (w n))))

/-- Microlocal estimate for the positive elliptic factor D+ν on
arbitrary graph pairs. The second cutoff remains in a prescribed
open neighbourhood. -/
def EllipticLaw (S : SphereChart E) (M : Model ℂ) (D : Set ℂ) («λ₀» : ℝ)
    (k : ℕ → ℝ) (Ψ : MicrolocalClass E) : Prop :=
  ∀ U : Set PhasePt, IsOpen U → U ⊆ phaseOpen M D →
    ∀ Q, Ψ.admissible Q → Ψ.support Q ⊆ U →
    ∃ (B : Family E) (L ε : ℕ → ℝ), Ψ.admissible B ∧ Ψ.support B ⊆ U ∧
      Moderate (scale k) L ∧ Negligible (scale k) ε ∧
      ∀ n, Elliptic S.D (Q n) (B n) (parameter «λ₀» (k n)) (L n) (ε n)

/-- Egorov off the canonical relation. Separation refers to a
parametrized Hamilton path for every point of the target microsupport,
not just one central ray or a patch-to-patch map. -/
def EgorovLaw (S : SphereChart E) (M : Model ℂ) («λ₀» : ℝ)
    (k : ℕ → ℝ) (Ψ : MicrolocalClass E) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ C, Band S «λ₀» k C →
    ∀ J B, Ψ.admissible J → Ψ.admissible B →
    (∀ x ∈ Ψ.support J, BackPath M «λ₀» T x (Ψ.core B)) →
    ∃ η : ℕ → ℝ, Negligible (scale k) η ∧ (∀ m, 0 ≤ η m) ∧
      ∀ m, ∀ s ∈ Icc 0 T, ∀ v, ‖J m (S.U s (C m (v - B m v)))‖ ≤ η m * ‖v‖

/-- References for the six distinct laws are Zworski, Chapters 4,
8, 11, 12 and 14. They use a common symbol calculus. -/
structure LocalCalculus (A : Op ℂ LocalOp) (S : SphereChart E) (M : Model ℂ)
    («λ₀» : ℝ) (D : Set ℂ) (k : ℕ → ℝ) (read : E →L[ℂ] Waves area)
    (Ψ : MicrolocalClass E) : Prop where
  standard : CutoffLaws M D k Ψ
  functional : FunctionalLaw S M «λ₀» k Ψ
  locality : LocalityLaw D k read Ψ
  localization : LocalizationLaw A M D k read Ψ
  elliptic : EllipticLaw S M D «λ₀» k Ψ
  egorov : EgorovLaw S M «λ₀» k Ψ

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
