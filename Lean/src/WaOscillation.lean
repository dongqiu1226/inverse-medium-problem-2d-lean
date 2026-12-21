import WaDual

/-! Lemma 3.1, lines 613–617. The exponential time profile is holomorphic in
the Banach algebra of continuous signals. Sharp exponential type comes
from the pointwise real part rather than a Banach-algebra norm bound. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate RealInnerProductSpace
namespace Helmholtz.WaveWindow.Control

open Complex (I)

def tick (T : ℝ) : Window ℂ T where
  toFun t := I*(t.val:ℂ)
  continuous_toFun := continuous_const.mul (Complex.continuous_ofReal.comp continuous_subtype_val)

def oscillation (T : ℝ) (z : ℂ) : Window ℂ T := NormedSpace.exp (z • tick T)

def harmonicTime (z : ℂ) (t : ℝ) := Complex.exp (I*z*(t:ℂ))

theorem oscillation_value (T : ℝ) (z : ℂ) (t : Icc (-T) (0:ℝ)) :
    oscillation T z t = harmonicTime z t.val := by
  let e := ContinuousMap.evalAlgHom ℂ ℂ t
  have he : Continuous e := continuous_eval_const t
  change e (NormedSpace.exp (z • tick T)) = _
  rw [NormedSpace.map_exp e he, ← Complex.exp_eq_exp_ℂ]
  change Complex.exp (z * (I*(t.val:ℂ))) = _
  rw [harmonicTime]
  congr 1
  ring

theorem oscillation_entire (T : ℝ) : Differentiable ℂ (oscillation T) :=
  differentiable_exp_smul_const ℂ (tick T)

theorem oscillation_type (T : ℝ) (z : ℂ) :
    ‖oscillation T z‖ ≤ Real.exp (T*|z.im|) := by
  rw [ContinuousMap.norm_le _ (Real.exp_pos _).le]
  intro t
  rw [oscillation_value,harmonicTime,Complex.norm_exp,Real.exp_le_exp]
  have h₁ := t.property.1
  have h₂ := t.property.2
  have h₃ := mul_le_mul (show z.im ≤ |z.im| from le_abs_self _)
    (show -t.val ≤ T by linarith) (by linarith : 0 ≤ -t.val) (abs_nonneg _)
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im]
  linarith

theorem harmonic_zero (z : ℂ) : harmonicTime z 0 = 1 := by simp [harmonicTime]

theorem harmonic_deriv (z : ℂ) (t : ℝ) :
    HasDerivAt (harmonicTime z) (I*z*harmonicTime z t) t := by
  have h := (((hasDerivAt_id' (t:ℂ)).const_mul (I*z)).cexp).comp_ofReal
  simpa only [harmonicTime,mul_one,mul_comm (Complex.exp _)] using! h

theorem harmonic_continuous (z : ℂ) : Continuous (harmonicTime z) :=
  continuous_iff_continuousAt.mpr (fun t ↦ (harmonic_deriv z t).continuousAt)

theorem velocity_deriv (z : ℂ) (t : ℝ) :
    HasDerivAt (fun r ↦ I*z*harmonicTime z r) (-(z^2)*harmonicTime z t) t := by
  have h := (harmonic_deriv z t).const_mul (I*z)
  rw [show I*z*(I*z*harmonicTime z t) = -(z^2)*harmonicTime z t by
    rw [show I*z*(I*z*harmonicTime z t) = Complex.I^2*z^2*harmonicTime z t by ring,Complex.I_sq]
    ring] at h
  exact h

#print axioms oscillation_value
#print axioms oscillation_entire
#print axioms oscillation_type
#print axioms harmonic_zero
#print axioms harmonic_deriv
#print axioms harmonic_continuous
#print axioms velocity_deriv
end Helmholtz.WaveWindow.Control
end
