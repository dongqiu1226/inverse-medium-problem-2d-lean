import Helmholtz.P1S6FourierSupport
import Helmholtz.P1S6SpatialIMS

/-! Lemma 6.2, lines 2310–2332. Class C. Local weak derivatives and the two energy identities for compact real cutoffs. None of these analytic inputs contain a microlocal estimate, a resolvent or an asymptotic family. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model Filter
open scoped Real
namespace Cone


open TestSpace

def testDiff (φ : CompactTest) (e : ℂ) :=
  embed area (⟨fun z => fderiv ℝ φ.val (coordinates z) e,
    (((φ.property.1.fderiv_right (m:=∞) le_rfl).clm_apply contDiff_const).continuous.comp
      coordinates.continuous)⟩ : C(Disk,ℂ))

def DerivativeOn (D : Set ℂ) (u a : Waves area) (e : ℂ) :=
  ∀ φ : CompactTest, tsupport φ.val ⊆ D →
    inner ℂ (insertTest φ) a = -inner ℂ (testDiff φ e) u

def InteriorRegularity : Prop :=
  ∀ (M : Model ℂ) (h : ℝ), 0 < h → ∀ u g : Waves area,
    Weak insertTest (freeDifferential h) (baseOp area coordinates M) u g →
    ∀ D : Set ℂ, IsOpen D → closure D ⊆ Metric.ball (0:ℂ) 4 →
    ∃ a b : Waves area, DerivativeOn D u a 1 ∧ DerivativeOn D u b Complex.I

def refractive (M : Model ℂ) : C(ℂ,ℝ) := ⟨fun z => 1 + M.r z,continuous_const.add M.sr.continuous⟩

def gradTerm (φ : C(ℂ,ℝ)) (hs : ContDiff ℝ ∞ φ) (u a : Waves area) (e : ℂ) :=
  spatial φ a + spatial (derivCut φ hs e) u

def energyTerm (φ : C(ℂ,ℝ)) (hs : ContDiff ℝ ∞ φ) (u a : Waves area) (e : ℂ) :=
  (inner ℂ a (spatial φ (gradTerm φ hs u a e + spatial (derivCut φ hs e) u))).re

/-- The ordinary weak Green identity tested with φ²u, after taking real parts. -/
def GreenTesting : Prop :=
  ∀ (M : Model ℂ) (h : ℝ), 0 < h → ∀ u g : Waves area,
    Weak insertTest (freeDifferential h) (baseOp area coordinates M) u g →
    ∀ D : Set ℂ, IsOpen D → closure D ⊆ Metric.ball (0:ℂ) 4 →
    ∀ a b : Waves area, DerivativeOn D u a 1 → DerivativeOn D u b Complex.I →
    ∀ φ : C(ℂ,ℝ), ∀ hs : ContDiff ℝ ∞ φ, tsupport φ ⊆ D →
    h^2 * (energyTerm φ hs u a 1 + energyTerm φ hs u b Complex.I) =
      (inner ℂ (spatial φ u) (spatial (refractive M) (spatial φ u) + spatial φ g)).re

def power (φ : C(ℂ,ℝ)) (h : ℝ) (u : Waves area) := fun ξ => ‖sample φ h ξ u‖^2

/-- Plancherel at orders zero and one, using unnormalized Fourier amplitudes. -/
def GradientPlancherel : Prop :=
  ∀ (h : ℝ), 0 < h → ∀ D : Set ℂ, IsOpen D → closure D ⊆ Metric.ball (0:ℂ) 4 →
    ∀ u a b : Waves area, DerivativeOn D u a 1 → DerivativeOn D u b Complex.I →
    ∀ φ : C(ℂ,ℝ), ∀ hs : ContDiff ℝ ∞ φ, tsupport φ ⊆ D →
      Integrable (power φ h u) volume ∧
      Integrable (fun ξ => ‖ξ‖^2 * power φ h u ξ) volume ∧
      (∫ ξ, power φ h u ξ) = (2*π*h)^2 * ‖spatial φ u‖^2 ∧
      (∫ ξ, ‖ξ‖^2 * power φ h u ξ) =
        (2*π*h)^2 * (h^2 * (‖gradTerm φ hs u a 1‖^2 + ‖gradTerm φ hs u b Complex.I‖^2))

theorem index_bound (M : Model ℂ) (bg : M.Background) (v : Waves area) :
    (inner ℂ v (spatial (refractive M) v)).re ≤ ‖v‖^2 := by
  have he : ‖spatial (refractive M)‖ ≤ 1 := by
    refine pointwise_bound area _ zero_le_one ?_
    intro z
    change ‖((1 + M.r (coordinates z):ℝ):ℂ)‖ ≤ 1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [(bg.range (coordinates z)).1])]
    exact (bg.range _).2
  have hh := ((spatial (refractive M)).le_opNorm v).trans
    (mul_le_of_le_one_left (norm_nonneg v) he)
  exact (Complex.re_le_norm _).trans ((norm_inner_le_norm (𝕜:=ℂ) _ _).trans (by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)))


#print axioms testDiff
#print axioms DerivativeOn
#print axioms InteriorRegularity
#print axioms refractive
#print axioms gradTerm
#print axioms energyTerm
#print axioms GreenTesting
#print axioms power
#print axioms GradientPlancherel
#print axioms index_bound
end Cone
end Helmholtz.Instability.P1HS

