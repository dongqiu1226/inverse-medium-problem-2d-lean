import ScKernelShift

/-! The signed stencil uses both signs of the translation parameter.
Move the sign into the dilation in the ordinary real convolution
and differentiate the compact left factor in that coordinate. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Set MeasureTheory
open scoped ContDiff

namespace SignedKernel

abbrev realMul := ContinuousLinearMap.mul ℝ ℝ

def dilation (r : ℝ) : Plane →L[ℝ] Plane := (-r)⁻¹ • ContinuousLinearMap.id ℝ Plane
def rescaled (r : ℝ) (f : ScalarField) (y : Plane) := f ((-r) • y)

variable {k f : ScalarField} {r : ℝ}

theorem shifted_argument (hr : r ≠ 0) (x z : Plane) :
    (-r) • ((-r)⁻¹ • x-z) = x+r • z := by
  rw [smul_sub,smul_inv_smul₀ (neg_ne_zero.mpr hr),neg_smul,sub_neg_eq_add]

theorem scaled_eq (hr : r ≠ 0) (k f : ScalarField) :
    average k r f = convolution k (rescaled r f) realMul volume ∘ dilation r := by
  funext x
  change (∫ z : Plane, k z*f (x+r • z)) = ∫ z : Plane, k z*f ((-r) • ((-r)⁻¹ • x-z))
  simp_rw [shifted_argument hr]

theorem cont (hf : Continuous f) (r : ℝ) : Continuous (rescaled r f) :=
  hf.comp (continuous_id.const_smul (-r))

theorem smooth (hk : IsTest k) (hf : Continuous f) (hr : r ≠ 0) :
    ContDiff ℝ ∞ (average k r f) := by
  rw [scaled_eq hr]
  exact (hk.2.contDiff_convolution_left realMul hk.1 (cont hf r).locallyIntegrable).comp
    (dilation r).contDiff

theorem differentiate (hk : IsTest k) (hf : Continuous f) (hr : r ≠ 0) (v x : Plane) :
    step (average k r f) v x = (-1/r)*average (step k v) r f x := by
  have hg : LocallyIntegrable (rescaled r f) volume := (cont hf r).locallyIntegrable
  have hd := hk.2.hasFDerivAt_convolution_left (μ:=volume) realMul
    (hk.1.of_le (by simp)) hg (dilation r x)
  have ht : HasCompactSupport (fderiv ℝ k) := hk.2.fderiv ℝ
  have hi := ht.convolutionExists_left (μ:=volume) (realMul.precompL Plane)
    (hk.1.continuous_fderiv (by simp)) hg (dilation r x)
  rw [step,scaled_eq hr,(hd.comp x (dilation r).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply]
  change convolution (fderiv ℝ k) (rescaled r f) (realMul.precompL Plane) volume
    (dilation r x) ((-r)⁻¹ • v) = _
  rw [map_smul,smul_eq_mul,convolution_def,ContinuousLinearMap.integral_apply hi]
  change (-r)⁻¹*(∫ z : Plane, fderiv ℝ k z v * f ((-r) • ((-r)⁻¹ • x-z))) = _
  simp_rw [shifted_argument hr]
  rw [inv_neg,neg_div,one_div] <;> rfl

end SignedKernel

theorem test_convolution : TestConvolution := by
  intro k hk f hf r hr
  exact ⟨SignedKernel.smooth hk hf.1 hr,SignedKernel.differentiate hk hf.1 hr⟩

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
