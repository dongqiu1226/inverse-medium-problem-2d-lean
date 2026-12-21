import Helmholtz.P1S4ConstantModel
import Helmholtz.P1S4UnifAmp
import Helmholtz.P1S4ClockDiff

/-! Lemma 4.4, C. Exact Fourier multipliers of the clock,
the transfer profile, and the two reference resolvents. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Spectrum
open Helmholtz.P1S4Resolvent Helmholtz.P1S4Amplitudes
open Helmholtz.P1S4Evolution Helmholtz.P1S4Profile
open scoped Real ContDiff SchwartzMap
namespace Helmholtz.P1S4FreeAction

variable {a c C h : ℝ} (N : Model (fun _ => a) h c C)
variable {χ : ℝ → ℝ} {q g : 𝓢(ℝ,ℂ)}

theorem norm_change (h : ℝ) (ξ : Plane) : ‖(2*π*h) • ξ‖^2 = energy h ξ := by
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  rfl

theorem coordinate_eq (ha : 0 < a) (h : ℝ) (ξ : Plane) :
    coordinate (index ha h ξ) = (spectral a ((2*π*h) • ξ):ℂ) := by
  rw [spectral,norm_change]
  rfl

theorem reference (ha : 0 < a) (u : State) :
    ∀ᵐ ξ ∂volume, (𝓕 (N.reference u) : State) ξ =
      response a ((2*π*h) • ξ) * (𝓕 u : State) ξ := by
  filter_upwards [N.reference_eq ha u] with ξ hξ
  rw [hξ,response,norm_change]
  rfl

theorem wave_action (ha : 0 < a) (t : ℝ) (u : State) :
    ∀ᵐ ξ ∂volume, (𝓕 (wave N.J t u) : State) ξ =
      character t (spectral a ((2*π*h) • ξ)) * (𝓕 u : State) ξ := by
  have hc : Continuous (character t) := by unfold character; fun_prop
  rw [← exponential N.adjoint]
  filter_upwards [diagonalize (N.constant_action ha) N.adjoint hc u] with ξ hξ
  rw [hξ,coordinate_eq]

theorem smooth_action (ha : 0 < a) (g : 𝓢(ℝ,ℂ)) (u : State) :
    ∀ᵐ ξ ∂volume, (𝓕 (smooth N.J g u) : State) ξ =
      g (spectral a ((2*π*h) • ξ)) * (𝓕 u : State) ξ := by
  have hc : Continuous (fun z : ℂ => g z.re) := g.continuous.comp Complex.continuous_re
  filter_upwards [diagonalize (N.constant_action ha) N.adjoint hc u] with ξ hξ
  unfold smooth
  rw [hξ,coordinate_eq,Complex.ofReal_re]

theorem clock_action (H : Clock χ q g) (ha : 0 < a) (t : ℝ) (u : State) :
    ∀ᵐ ξ ∂volume, (𝓕 (wave (smooth N.J q) t u) : State) ξ =
      character t (q (spectral a ((2*π*h) • ξ))) * (𝓕 u : State) ξ := by
  have hc : Continuous (fun z : ℂ => character t (q z.re)) := by
    unfold character
    fun_prop
  rw [H.compose N.adjoint]
  filter_upwards [diagonalize (N.constant_action ha) N.adjoint hc u] with ξ hξ
  rw [hξ,coordinate_eq,Complex.ofReal_re]

#print axioms norm_change
#print axioms coordinate_eq
#print axioms reference
#print axioms wave_action
#print axioms smooth_action
#print axioms clock_action
end Helmholtz.P1S4FreeAction
end
