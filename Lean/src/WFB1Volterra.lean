import Mathlib

/-!
Class C, Lemmas 5.2 and 5.5, source/main.tex 1478–1514 and 1640–1659.
On the unit time interval the normalized Jacobi equation has kernel
(t-s)₊. Bundle its integral as a bounded linear operator so that parameter
derivatives never differentiate the kernel in the time variable.
-/
noncomputable section
namespace Helmholtz.WFB1.Jacobi
open MeasureTheory Set
open scoped unitInterval

abbrev Path := C(I, ℝ)
abbrev Op := Path →L[ℝ] Path

def kern (t s : I) : ℝ := max ((t : ℝ) - (s : ℝ)) 0

theorem kern_le (t s : I) : ‖kern t s‖ ≤ 1 := by
  rw [Real.norm_eq_abs, kern, abs_of_nonneg (le_max_right _ _)]
  exact max_le ((sub_le_self _ s.property.1).trans t.property.2) zero_le_one

theorem kern_integrable (t : I) (f : Path) :
    Integrable (fun s ↦ kern t s * f s) volume := by
  have hc : Continuous (fun s ↦ kern t s * f s) := by unfold kern; fun_prop
  simpa using hc.continuousOn.integrableOn_compact (μ := volume) isCompact_univ

def integrate (f : Path) : Path where
  toFun t := ∫ s : I, kern t s * f s
  continuous_toFun := by
    have hc : Continuous (Function.uncurry (fun t s : I ↦ kern t s * f s)) := by
      unfold Function.uncurry kern
      fun_prop
    simpa using continuous_parametric_integral_of_continuous (μ := volume) hc isCompact_univ

theorem integrate_bound (f : Path) : ‖integrate f‖ ≤ ‖f‖ := by
  apply ((integrate f).norm_le (norm_nonneg _)).mpr
  intro t
  have h : ∀ᵐ s : I ∂volume, ‖kern t s * f s‖ ≤ ‖f‖ := by
    filter_upwards with s
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (kern_le t s)).trans (f.norm_coe_le_norm s)
  change ‖∫ s : I, kern t s * f s‖ ≤ ‖f‖
  simpa using norm_integral_le_of_norm_le_const h

def linearIntegral : Path →ₗ[ℝ] Path where
  toFun := integrate
  map_add' f g := by
    ext t
    change (∫ s : I, kern t s * (f s + g s)) = _ + _
    simp_rw [mul_add]
    exact integral_add (kern_integrable t f) (kern_integrable t g)
  map_smul' a f := by
    ext t
    change (∫ s : I, kern t s * (a * f s)) = a * ∫ s : I, kern t s * f s
    simp_rw [mul_left_comm (kern t _) a]
    exact integral_const_mul _ _

def volterra : Op := linearIntegral.mkContinuous 1 fun f ↦ by
  rw [one_mul]
  exact integrate_bound f

def weighted : Path →L[ℝ] Op :=
  (ContinuousLinearMap.compL ℝ Path Path Path volterra).comp (ContinuousLinearMap.mul ℝ Path)

theorem weighted_apply (K Y : Path) (t : I) :
    weighted K Y t = ∫ s : I, kern t s * (K s * Y s) := rfl

theorem weighted_bound (K : Path) : ‖weighted K‖ ≤ ‖K‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  exact (integrate_bound (K * f)).trans (norm_mul_le _ _)

#print axioms kern_le
#print axioms kern_integrable
#print axioms integrate_bound
#print axioms weighted_apply
#print axioms weighted_bound
end Helmholtz.WFB1.Jacobi
end
