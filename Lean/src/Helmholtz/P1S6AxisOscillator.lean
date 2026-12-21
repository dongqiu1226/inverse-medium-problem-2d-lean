import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Lemma 6.2, lines 2221–2237, 2391–2401. Class C. First integrals for the linear oscillator after the change of transverse coordinate to sinh. This gives parity after one half turn for either sign of the horizontal momentum. -/
noncomputable section
open Set Real
namespace Helmholtz.Instability.P1Flow.Axis

variable {Y Z y v : ℝ → ℝ} {l p s : ℝ}


theorem no_change {f : ℝ → ℝ} (hs : 0 < s)
    (hf : ∀ r ∈ Icc 0 s, HasDerivAt f 0 r) : f s = f 0 := by
  obtain ⟨r,_,hr⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hs
    (fun r h => (hf r h).continuousAt.continuousWithinAt)
    (fun r h => hf r (Ioo_subset_Icc_self h))
  rw [sub_zero,eq_div_iff hs.ne',zero_mul] at hr
  exact sub_eq_zero.mp hr.symm

set_option maxHeartbeats 500000 in
theorem half_oscillator (hs : 0 < s) (hp : p ≠ 0)
    (hY : ∀ r ∈ Icc 0 s, HasDerivAt Y (2*l*Z r) r)
    (hZ : ∀ r ∈ Icc 0 s, HasDerivAt Z (-(2*l*p^2)*Y r) r)
    (hc : cos (2*l*p*s) = -1) (hn : sin (2*l*p*s) = 0) :
    Y s = -Y 0 ∧ Z s = -Z 0 := by
  let C := fun r => cos (2*l*p*r)
  let S := fun r => sin (2*l*p*r)
  have dc (r : ℝ) : HasDerivAt C (-(S r)*(2*l*p)) r := by
    simpa only [C,S,mul_one] using! ((hasDerivAt_id' r).const_mul (2*l*p)).cos
  have ds (r : ℝ) : HasDerivAt S (C r*(2*l*p)) r := by
    simpa only [C,S,mul_one] using! ((hasDerivAt_id' r).const_mul (2*l*p)).sin
  have he := no_change (f:=fun r => p * Y r * C r - Z r * S r) hs (by
    intro r hr
    have hd := (((hY r hr).const_mul p).mul (dc r)).sub ((hZ r hr).mul (ds r))
    have hz : p * (2*l*Z r) * C r + p * Y r * (-(S r)*(2*l*p)) -
        (-(2*l*p^2)*Y r * S r + Z r * (C r*(2*l*p))) = 0 := by ring
    rw [hz] at hd
    exact hd)
  have hf := no_change (f:=fun r => p * Y r * S r + Z r * C r) hs (by
    intro r hr
    have hd := (((hY r hr).const_mul p).mul (ds r)).add ((hZ r hr).mul (dc r))
    have hz : p * (2*l*Z r) * S r + p * Y r * (C r*(2*l*p)) +
        (-(2*l*p^2)*Y r * C r + Z r * (-(S r)*(2*l*p))) = 0 := by ring
    rw [hz] at hd
    exact hd)
  simp only [C,S,hc,hn,mul_zero,cos_zero,sin_zero,mul_one,mul_neg,sub_zero,
    zero_add] at he hf
  constructor
  · apply mul_left_cancel₀ hp
    rw [mul_neg]
    linarith
  linarith

#print axioms no_change
#print axioms half_oscillator
end Helmholtz.Instability.P1Flow.Axis

