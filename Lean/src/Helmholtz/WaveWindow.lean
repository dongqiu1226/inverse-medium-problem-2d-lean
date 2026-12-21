import Mathlib
import Helmholtz.WaveBudget

/-! Middle-third window in the proof of Lemma 3.1.
The cutoff Fourier estimate and the energy oscillation bound are inputs.
The window bounds and absorption are consequences. -/
noncomputable section
open MeasureTheory Set

namespace Helmholtz.WaveWindow

def full (T : ℝ) (E : ℝ → ℝ) : ℝ :=
  ∫ t in (-T)..0, E t ^ 2

def middle (T : ℝ) (E : ℝ → ℝ) : ℝ :=
  ∫ t in (-2*T/3)..(-T/3), E t ^ 2

-- Paper Lemma 3.1, lines 573–623. Classification C (proof for this application).
theorem oscillation_sq {T Y d : ℝ} (ht : 0 ≤ T)
    (h : |d| ≤ Real.sqrt T * Y) : d ^ 2 ≤ T * Y ^ 2 := by
  have hs := pow_le_pow_left₀ (abs_nonneg d) h 2
  rwa [sq_abs, mul_pow, Real.sq_sqrt ht] at hs

-- Paper Lemma 3.1, lines 573–623. Classification C (proof for this application).
theorem windows {T Y : ℝ} (ht : 0 < T) (E : ℝ → ℝ) (hc : ContinuousOn E (Icc (-T) 0))
    (he : ∀ t ∈ Icc (-T) 0, |E t - E 0| ≤ Real.sqrt T * Y) :
    full T E ≤ 2*T * (E 0 ^ 2 + T*Y^2) ∧
    T*E 0^2 ≤ 6 * middle T E + 2*T^2*Y^2 := by
  have h2 : ContinuousOn (fun t => E t ^ 2) (Icc (-T) 0) := hc.pow 2
  have hsub : Icc (-2*T/3) (-T/3) ⊆ Icc (-T) 0 := by
    intro t hx
    rcases hx with ⟨ha,hb⟩
    exact ⟨by linarith, by linarith⟩
  have hm : ContinuousOn (fun t => 2 * (E t ^ 2)) (Icc (-2*T/3) (-T/3)) :=
    continuousOn_const.mul (h2.mono hsub)
  have hd : ∀ t ∈ Icc (-T) 0, (E t - E 0)^2 ≤ T*Y^2 :=
    fun t hx => oscillation_sq ht.le (he t hx)
  constructor
  · have hu : (∫ t in (-T)..0, E t ^ 2) ≤
        ∫ _t : ℝ in (-T)..0, 2 * (E 0 ^ 2 + T*Y^2) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (h2.intervalIntegrable_of_Icc (by linarith)) intervalIntegrable_const ?_
      intro t hx
      exact upper_integrand (hd t hx)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hu
    unfold full
    linarith only [hu]
  · have hl : (∫ _t : ℝ in (-2*T/3)..(-T/3), E 0 ^ 2 - 2*T*Y^2) ≤
        ∫ t in (-2*T/3)..(-T/3), 2 * (E t ^ 2) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        intervalIntegrable_const (hm.intervalIntegrable_of_Icc (by linarith)) ?_
      intro t hx
      have hx' : t ∈ Icc (-T) 0 := hsub hx
      simpa only [mul_assoc] using lower_integrand (hd t hx')
    rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hl
    unfold middle
    linarith only [hl]

/-- Here C denotes the constant after squaring the Fourier estimate. -/
-- Paper Lemma 3.1, lines 573–623. Classification C (proof for this application).
theorem terminal {T C Y : ℝ} (ht : 0 < T) (hc : 0 ≤ C)
    (hT : 24*C ≤ T^2) (E : ℝ → ℝ) (hec : ContinuousOn E (Icc (-T) 0))
    (he : ∀ t ∈ Icc (-T) 0, |E t - E 0| ≤ Real.sqrt T * Y)
    (hf : T^2 * middle T E ≤ C * (T^2 * Y^2 + full T E)) :
    E 0 ^ 2 ≤ 6*T * Y^2 := by
  obtain ⟨hu, hl⟩ := windows ht E hec he
  exact absorb_window ht hc hT hu hl hf

#print axioms oscillation_sq
#print axioms windows
#print axioms terminal

end Helmholtz.WaveWindow
end
