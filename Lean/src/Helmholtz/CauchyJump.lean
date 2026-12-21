import Helmholtz.HolomorphicPencil

/- Appendix B.1. Scalar Cauchy kernel on the enlarged interval.
The sign refers to the image half-plane, before pullback by the cubic. -/
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology Interval
namespace Helmholtz.Concentration.Lines

def turn (e : ℝ) : ℂ := -(e:ℂ) * I

def jumpLog (e : ℝ) (w : ℂ) : ℂ :=
  Complex.log (turn e * (w+2)) - Complex.log (turn e * (w-2))

theorem off_real {e : ℝ} {w : ℂ} (hw : 0 < e*w.im) (t : ℝ) :
    w-(t:ℂ) ≠ 0 := by
  intro h
  rw [sub_eq_zero.mp h, ofReal_im, mul_zero] at hw
  exact (lt_irrefl _) hw

theorem cauchy_continuous {e : ℝ} {w : ℂ} (hw : 0 < e*w.im) :
    Continuous (fun t : ℝ => (w-(t:ℂ))⁻¹) :=
  (continuous_const.sub continuous_ofReal).inv₀ (off_real hw)

/-- Rotate the entire segment into the right half-plane to fix a single branch. -/
theorem cauchy_primitive {e : ℝ} {w : ℂ} (hw : 0 < e*w.im) (t : ℝ) :
    HasDerivAt (fun s : ℝ => -Complex.log (turn e * (w-(s:ℂ)))) (w-(t:ℂ))⁻¹ t := by
  have hslit : turn e * (w-(t:ℂ)) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    left
    simpa [turn, mul_re, mul_im, mul_comm] using hw
  have he : turn e ≠ 0 := left_ne_zero_of_mul (slitPlane_ne_zero hslit)
  have hd := (((hasDerivAt_id' t).ofReal_comp.const_sub w).const_mul (turn e)).clog_real hslit
  have h₀ := off_real hw t
  convert hd.neg using 1
  all_goals try rfl
  all_goals try simp only [ofReal_one]
  all_goals field_simp <;> ring

theorem integral_cauchy {e : ℝ} {w : ℂ} (hw : 0 < e*w.im) :
    (∫ t in (-2:ℝ)..2, (w-(t:ℂ))⁻¹) = jumpLog e w := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ => -Complex.log (turn e * (w-(s:ℂ))))
    (fun t _ => cauchy_primitive hw t) ((cauchy_continuous hw).intervalIntegrable _ _)]
  unfold jumpLog
  push_cast
  rw [sub_neg_eq_add]
  ring

theorem jumpLog_continuous {e T : ℝ} (he : e = 1 ∨ e = -1) (ht : |T| ≤ 1) :
    ContinuousAt (jumpLog e) (T:ℂ) := by
  obtain ⟨hl,hr⟩ := abs_le.mp ht
  have hu : turn e * ((T:ℂ)+2) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    right
    rcases he with rfl | rfl <;> simp [turn, mul_im] <;> linarith
  have hd : turn e * ((T:ℂ)-2) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    right
    rcases he with rfl | rfl <;> simp [turn, mul_im] <;> linarith
  exact ((continuousAt_clog hu).comp (f := fun w : ℂ => turn e * (w+2))
    (show ContinuousAt (fun w : ℂ => turn e * (w+2)) (T:ℂ) by fun_prop)).sub
    ((continuousAt_clog hd).comp (f := fun w : ℂ => turn e * (w-2))
    (show ContinuousAt (fun w : ℂ => turn e * (w-2)) (T:ℂ) by fun_prop))

theorem jumpLog_value {e T : ℝ} (he : e = 1 ∨ e = -1) (ht : |T| ≤ 1) :
    jumpLog e T = (Real.log ((2+T)/(2-T)) : ℂ) - (e:ℂ) * Real.pi * I := by
  obtain ⟨hl,hr⟩ := abs_le.mp ht
  have hp : 0 < 2+T := by linarith
  have hm : 0 < 2-T := by linarith
  have hn : turn e ≠ 0 := by rcases he with rfl | rfl <;> simp [turn]
  unfold jumpLog
  rw [show turn e * ((T:ℂ)+2) = ((2+T : ℝ):ℂ) * turn e by push_cast; ring,
      show turn e * ((T:ℂ)-2) = ((2-T : ℝ):ℂ) * (-turn e) by push_cast; ring,
      Complex.log_ofReal_mul hp hn, Complex.log_ofReal_mul hm (neg_ne_zero.mpr hn),
      Real.log_div hp.ne' hm.ne']
  rcases he with rfl | rfl <;>
    simp [turn, Complex.log_I, Complex.log_neg_I] <;> ring

#print axioms off_real
#print axioms cauchy_continuous
#print axioms cauchy_primitive
#print axioms integral_cauchy
#print axioms jumpLog_continuous
#print axioms jumpLog_value
end Helmholtz.Concentration.Lines
end
