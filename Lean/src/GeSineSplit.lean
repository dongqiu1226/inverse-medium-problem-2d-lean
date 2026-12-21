import GeDiagonalFTC

/-!
Lemma 5.4, lines 1601–1606. Classification C.
The actual split is built from the unsquared phase difference.
The gap is the norm of the complex exponential difference already
used in the two-source measurement estimate.
-/

noncomputable section
namespace Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Data MeasureTheory Set Metric Filter
open scoped Topology ContDiff Real

def lifted (k : ℝ) (w : Phase) (x y : ℝ) := Real.sin (k*w x y)/k
def leftOver (k : ℝ) (w : Phase) := w - lifted k w
def factor (k : ℝ) (w : Phase) (x y : ℝ) := gap (k*w x y)^2 / 2

theorem gap_identity (t : ℝ) : gap t^2 / 2 = 1 - Real.cos t := by
  have he := Real.cos_two_mul (t/2)
  rw [show 2*(t/2) = t by ring] at he
  rw [gap_sin,mul_pow,sq_abs]
  nlinarith [Real.sin_sq_add_cos_sq (t/2)]

theorem gap_limit (t : ℝ) : gap t ≤ 2 := by
  rw [gap_sin]
  linarith [Real.abs_sin_le_one (t/2)]

theorem sine_bound (t : ℝ) : |Real.sin t| ≤ gap t := by
  have he := Real.sin_two_mul (t/2)
  rw [show 2*(t/2) = t by ring] at he
  rw [gap_sin,he,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

variable {k : ℝ} {w : Phase}

theorem lift_cont (hw : Joint w) (k : ℝ) : Joint (lifted k w) :=
  (Real.continuous_sin.comp (continuous_const.mul hw)).div_const _

theorem factor_cont (hw : Joint w) (k : ℝ) : Joint (factor k w) :=
  ((gap_continuous.comp (continuous_const.mul hw)).pow 2).div_const _

theorem sine_derivative {f : ℝ → ℝ} {s : ℝ} (hk : 0 < k)
    (hf : DifferentiableAt ℝ f s) :
    HasDerivAt (fun u ↦ f u - Real.sin (k*f u)/k)
      (gap (k*f s)^2/2 * deriv f s) s := by
  have h := hf.hasDerivAt.sub (((hf.hasDerivAt.const_mul k).sin).div_const k)
  rw [gap_identity]
  refine h.congr_deriv ?_
  field_simp <;> ring

theorem tangent_split (hk : 0 < k) (hw : firstRegular w) :
    tangent (leftOver k w) = fun s t ↦ factor k w s t * tangent w s t := by
  funext s t
  exact (sine_derivative hk (hw.2.2.2.1 s t)).deriv

theorem second_split (hk : 0 < k) (hw : firstRegular w) :
    second (leftOver k w) = fun s t ↦ factor k w s t * second w s t := by
  funext s t
  exact (sine_derivative hk (hw.2.2.2.2 s t)).deriv

theorem split_regular (hk : 0 < k) (hw : firstRegular w) :
    firstRegular (leftOver k w) := by
  refine ⟨hw.1.sub (lift_cont hw.1 k),?_,?_,?_,?_⟩
  · rw [tangent_split hk hw]
    exact (factor_cont hw.1 k).mul hw.2.1
  · rw [second_split hk hw]
    exact (factor_cont hw.1 k).mul hw.2.2.1
  · exact fun s t ↦ (sine_derivative hk (hw.2.2.2.1 s t)).differentiableAt
  · exact fun s t ↦ (sine_derivative hk (hw.2.2.2.2 s t)).differentiableAt

theorem split_zero (k : ℝ) (hz : ∀ t, w t t = 0) :
    ∀ t, leftOver k w t t = 0 := by
  intro t
  simp [leftOver,lifted,hz]

theorem split_identity (k : ℝ) (w : Phase) : w = lifted k w + leftOver k w := by
  unfold leftOver
  abel

#print axioms gap_identity
#print axioms gap_limit
#print axioms sine_bound
#print axioms lift_cont
#print axioms factor_cont
#print axioms sine_derivative
#print axioms tangent_split
#print axioms second_split
#print axioms split_regular
#print axioms split_zero
#print axioms split_identity
end Helmholtz.Simple.PhaseLift.Single
end
