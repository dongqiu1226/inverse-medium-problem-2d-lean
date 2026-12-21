import P1S5ConeSymbol
import P1S5TraceInversion
import Helmholtz.SliceReconstruction

/-!
Class C. Lemma 5.9, source/main.tex 3102–3112.
Recover the first metric profile exactly, with the manuscript's
angular-frequency normalization and both one-dimensional constants.
-/
noncomputable section
namespace Helmholtz.P1S5Slice
open Helmholtz.Concentration Helmholtz.Concentration.Lines Helmholtz.P1S5Cone
open MeasureTheory Real Filter
open scoped FourierTransform
set_option maxHeartbeats 1500000

def integrand (G : Plane → ℂ) (v y η : ℝ) :=
  wave (-(y*η)) * ((|η|:ℝ):ℂ) * hat (imagPart G) !₂[η*v,η]

theorem inverse_normalization (G : Plane → ℂ) (v y : ℝ) :
    inverseSlice (imagPart G) !₂[v,y] =
      ((2*π:ℝ):ℂ)⁻¹ * ∫ η : ℝ, integrand G v y η := by
  have hr : root * root = ((2*π : ℝ) : ℂ) := by
    unfold root
    rw [← Complex.ofReal_mul,← pow_two,Real.sq_sqrt (by positivity)]
  unfold inverseSlice
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with η
  change root⁻¹ * (wave (-(y*η)) * (((|η|:ℝ):ℂ)/root * hat (imagPart G) !₂[η*v,η])) = _
  rw [integrand,← hr,mul_inv]
  ring

variable {G : Plane → ℂ} {c : ℝ} {D : ℕ}

theorem realTrace_value (hg : ConeDecay G c D) (hc : 0 < c) (hd : 4 ≤ D) (v y : ℝ) :
    realTrace G v 1 y = -((2*π:ℝ):ℂ) * inverseSlice (imagPart G) !₂[v,y] := by
  have hp : 0 < 2*π := by positivity
  rw [← trace_inversion hg hd v,Real.fourierInv_eq',inverse_normalization]
  have h : ((2*π:ℝ):ℂ)⁻¹ * (∫ η : ℝ, integrand G v y η) =
      ∫ t : ℝ, integrand G v y (2*π*t) := by
    rw [Measure.integral_comp_mul_left (integrand G v y) (2*π),
      abs_of_pos (inv_pos.mpr hp),Complex.real_smul,Complex.ofReal_inv]
  rw [h,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [differentiated_symbol hg hc hd,Real.inner_apply,smul_eq_mul,integrand]
  have hw : Complex.exp (((2*π*(t*y):ℝ):ℂ)*Complex.I) = wave (-(y*(2*π*t))) := by
    unfold wave
    congr 1
    push_cast
    ring
  rw [hw]
  ring

theorem principal_profile (hg : ConeDecay G c D) (hc : 0 < c) (hd : 4 ≤ D) (v y : ℝ) :
    (∫ σ : ℝ, (row G v 1 y σ).re) =
      -(2*π) * reconstructed (imagPart G) !₂[v,y] := by
  have hi := (row_decay hg (by omega : 1 < D) v y).int (by omega)
  have he := congrArg Complex.re (realTrace_value hg hc hd v y)
  refine (Complex.reCLM.integral_comp_comm hi).trans ?_
  change (∫ x, row G v 1 y x).re = _
  simpa only [realTrace,proj,ContinuousLinearMap.comp_apply,Complex.reCLM_apply,
    Complex.ofRealCLM_apply,Complex.ofReal_re,Complex.mul_re,Complex.neg_re,Complex.neg_im,
    Complex.ofReal_im,neg_zero,zero_mul,sub_zero,reconstructed] using he

#print axioms inverse_normalization
#print axioms realTrace_value
#print axioms principal_profile
end Helmholtz.P1S5Slice
end
