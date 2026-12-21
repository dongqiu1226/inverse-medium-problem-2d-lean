import Helmholtz.P1S4PacketRow
import Helmholtz.P1S4FreeAction

/-! Lemma 4.4, C. Fourier representation of the adjoint
kernel for the constant mass a. Use time 2πt throughout, in
agreement with the normalized time integral of the frozen product. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Rows Helmholtz.P1S4Mode Helmholtz.P1S4Resolvent
open Helmholtz.P1S4Profile Helmholtz.P1S4Calculus
open scoped Real ComplexConjugate
namespace Helmholtz.P1S4Actual

variable {b : Symbol} {A R a c C h : ℝ} {χ : ℝ → ℝ}

def tau (t : ℝ) := 2*π*t

def column (b : Symbol) (χ : ℝ → ℝ) (a h : ℝ) (p : Plane) (t : ℝ) (ξ : Plane) :=
  let ζ := (2*π*h) • ξ
  conj (mode p ξ * P1S4Radial.phase t (‖ζ‖^2 / a) * ↑(b p ζ * χ (‖ζ‖^2/a)))

theorem column_integrable (hb : Budget (lift b) A R) (hh : 0 < h)
    (H : Profile χ) (a : ℝ) (p : Plane) (t : ℝ) :
    Integrable (column b χ a h p t) := by
  have hc : Continuous (column b χ a h p t) := by
    have hχ := H.smooth.continuous
    have hb' : Continuous (b p) :=
      Complex.continuous_re.comp (hb.smooth.continuous.comp
        (show Continuous (fun ξ : Plane => (p,ξ)) by fun_prop)) |>.congr (by simp [lift])
    unfold column P1S4Radial.phase
    simp only [mode_eq]
    fun_prop
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R/h))
  intro ξ hξ
  by_contra h
  have hv := hb.vanish hh p ξ h
  apply hξ
  unfold column
  simp only [Complex.ofReal_mul]
  rw [mul_right_comm,← mul_assoc]
  change conj (value (lift b) _ p ξ * _ * _) = _
  rw [hv,zero_mul,zero_mul,map_zero]

theorem time_action (ha : 0 < a) (hh : 0 < h) (χ : ℝ → ℝ) (t : ℝ) (ξ : Plane) :
    time χ h (-h*tau t) (P1S4Spectrum.coordinate (index ha h ξ)) =
      conj (P1S4Radial.phase t (‖(2*π*h) • ξ‖^2 / a)) *
        (χ (‖(2*π*h) • ξ‖^2/a):ℂ) := by
  have he (x : Plane) : P1S4Calculus.energy (P1S4Amplitudes.spectral a x:ℂ) =
      ‖x‖^2/a := by
    rw [P1S4Calculus.energy,Complex.ofReal_re,P1S4Amplitudes.spectral,mul_inv,inv_inv]
    field_simp
    ring
  rw [time,P1S4FreeAction.coordinate_eq,he,P1S4Radial.phase,
    ← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  congr 2
  rw [mul_neg _ Complex.I,← neg_mul _ Complex.I,← Complex.ofReal_neg]
  congr 2
  unfold tau
  field_simp

theorem column_eq (hb : Budget (lift b) A R) (hh : 0 < h)
    (H : Profile χ) (N : Model (fun _ => a) h c C) (p : Plane) (t : ℝ) :
    ⇑(𝓕 (propagator N.J χ h (-h*tau t) (packet hb hh p)) : State) =ᵐ[volume]
      column b χ a h p t := by
  have ha : 0 < a := N.lower.trans_le (N.bounds 0).1
  have hc := continuous_time H.smooth.continuous H.compact H.positive h (-h*tau t)
  unfold propagator
  filter_upwards [P1S4Spectrum.diagonalize (N.constant_action ha) N.adjoint hc (packet hb hh p),
    packet_value hb hh p] with ξ hξ hx
  rw [hξ,hx,time_action ha hh,← conjugate]
  simp only [column,map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
  ring

#print axioms column_integrable
#print axioms time_action
#print axioms column_eq
end Helmholtz.P1S4Actual
end
