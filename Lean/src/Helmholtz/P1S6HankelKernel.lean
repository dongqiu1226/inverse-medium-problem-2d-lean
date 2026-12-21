import Helmholtz.P1S6Free
import Helmholtz.P1S6HankelAmplitude
import Helmholtz.P1S6EmissionSource

/-! Lemma 6.3, lines 2513–2555. Class C. The real and imaginary parts of the outgoing kernel are now taken from the same function B=(i/4)H₀⁽¹⁾. The diagonal value is prescribed only to avoid a branch convention at zero. DLMF 10.4.3 and 10.9.2 for positive arguments. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {A F : Waves μ →L[ℂ] Waves μ} {T : Kernel Ω} {B : Ω → Ω → ℂ}

open P1Flow Complex
open scoped Real

def Normalized (B : ℂ → ℂ) :=
  ∀ s : ℝ, 0 ≤ s → B s = ((B s).re:ℂ) + I / 4 * Bessel.J 0 s

variable (p : C(Ω,ℂ)) (t : ℝ) (B₀ : ℂ → ℂ)

def radial := scaledFree p t (Hankel.free B₀ t)
def radialReal (x y : Ω) := (radial p t B₀ x y).re

omit [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] in
theorem radial_symmetry (x y : Ω) : radialReal p t B₀ x y = radialReal p t B₀ y x := by
  unfold radialReal radial scaledFree Hankel.free
  rw [norm_sub_rev]

omit [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] in
theorem radial_eq (ht : 0 < t) (hB : Normalized B₀) :
    radial p t B₀ = outgoing p t⁻¹ (radialReal p t B₀) := by
  funext x y
  have hs := hB (t⁻¹ * ‖p x-p y‖) (by positivity)
  rw [Complex.ofReal_mul,Complex.ofReal_inv,mul_comm (t:ℂ)⁻¹,← div_eq_mul_inv] at hs
  rw [outgoing,radialReal,radial,scaledFree,Hankel.free,Complex.real_smul,Complex.re_ofReal_mul]
  push_cast
  linear_combination ((t:ℂ)^2)⁻¹ * hs

omit [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure μ] in
theorem radial_integrable
    (hi : Integrable (Function.uncurry (radial p t B₀)) (μ.prod μ)) :
    Integrable (Function.uncurry (radialReal p t B₀)) (μ.prod μ) := hi.re

#print axioms radial_symmetry
#print axioms radial_eq
#print axioms radial_integrable
end Helmholtz.Instability.P1HS

