import HourFSpectralGraph

noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap FourierTransform
open scoped InnerProduct ComplexConjugate Real Classical
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.P1S4Spectrum (Interval Symbol coordinate)

/-! Spectral identification of the positive-energy window used by
the time integral. This is an exact identity of continuous linear
operators, not an asymptotic comparison. -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Φ : Coordinates μ}
    {p : Ω → ℝ} {m : ℝ → Plane → ℝ} {χ : ℝ → ℝ} {h : ℝ} {Q : Op} {U : ℝ → Op}

theorem spectral_propagator (w : Weights (m h)) (hn : ∀ x, 0 < m h x)
    (onto : Function.Surjective Φ) (hp : Measurable p) (hp₀ : ∀ ξ, 0 ≤ p ξ)
    (rep : ∀ x y, operator w h x y ↔ spectralGraph Φ p x y)
    (ev : ∀ t, Mult Φ (phase p (1*t) h) (U t))
    (hQ : Mult Φ (fun ξ => (χ (p ξ):ℂ)) Q)
    (hc : Continuous χ) (hk : HasCompactSupport χ) (hs : tsupport χ ⊆ Ioi 0) :
    ∀ t, (U t).comp Q = Helmholtz.P1S4Resolvent.operator m χ h t := by
  intro t
  let F := Helmholtz.P1S4Calculus.time χ h t
  have hF : Continuous F := Helmholtz.P1S4Calculus.continuous_time hc hk hs h t
  rw [Helmholtz.P1S4Resolvent.operator,Helmholtz.P1S4Calculus.propagator,
    SpectralMap.actual_resolvent w hn onto hp hp₀ rep]
  symm
  apply mult_extensional (SpectralMap.naturality onto
    (SpectralMap.measurable_index hp hp₀) F hF)
  intro f
  filter_upwards [ev t (Q f),hQ f] with ξ he hq
  rw [comp_apply,he,hq]
  dsimp only [F]
  rw [Helmholtz.P1S4Calculus.time,SpectralMap.eval_index,
    phase,one_mul,mul_assoc]

theorem spectral_window_exists (w : Weights (m h)) (hn : ∀ x, 0 < m h x)
    (onto : Function.Surjective Φ) (hp : Measurable p) (hp₀ : ∀ ξ, 0 ≤ p ξ)
    (rep : ∀ x y, operator w h x y ↔ spectralGraph Φ p x y)
    (hc : Continuous χ) (hk : HasCompactSupport χ) (hs : tsupport χ ⊆ Ioi 0) :
    ∃ (U : ℝ → Op) (Q : Op), (∀ t, Mult Φ (phase p (1*t) h) (U t)) ∧
      Mult Φ (fun ξ => (χ (p ξ):ℂ)) Q ∧
      ∀ t, (U t).comp Q = Helmholtz.P1S4Resolvent.operator m χ h t := by
  obtain ⟨U,ev⟩ := spectral_flow onto hp 1 h
  obtain ⟨x,hx⟩ := hc.norm.exists_forall_ge_of_hasCompactSupport hk.norm
  obtain ⟨Q,_,hQ⟩ := spectral_multiplier Φ onto
    (Complex.continuous_ofReal.measurable.comp (hc.measurable.comp hp))
    (norm_nonneg (χ x)) (fun ξ => by rw [Function.comp_apply,Complex.norm_real];exact hx _)
  exact ⟨U,Q,ev,hQ,spectral_propagator w hn onto hp hp₀ rep ev hQ hc hk hs⟩

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
