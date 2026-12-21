import GeRigidStop

/-!
Lemmas 5.3 and 5.9. Classification A/C.
A primitive for an integrand continuous only on a closed interval.
Clamp before taking the global primitive, so the result applies to
the endpoint derivatives of a reparametrized C¹ path.
-/

noncomputable section
namespace Helmholtz.Simple.Rigidity
open Helmholtz.Data MeasureTheory Set Filter Metric
open Helmholtz.Simple.OpticalVariation Helmholtz.Simple.PhaseLift.Single
open scoped Topology ContDiff Real

variable {d e : ℝ} {f q : ℝ → ℝ}

def clampTo (d e t : ℝ) := min e (max d t)
def extended (d e : ℝ) (f : ℝ → ℝ) := fun t ↦ f (clampTo d e t)
def integralTo (d e : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∫ t in d..x, extended d e f t

theorem extension_cont (h : ContinuousOn f (Icc d e)) (he : d ≤ e) :
    Continuous (extended d e f) := by
  have hc : Continuous (clampTo d e) := by unfold clampTo; fun_prop
  exact h.comp_continuous hc (fun _ ↦ ⟨le_min he (le_max_left _ _),min_le_left _ _⟩)

theorem extended_eq (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc d e) :
    extended d e f x = f x := by
  simp [extended,clampTo,max_eq_right hx.1,min_eq_right hx.2]

theorem integral_end (f : ℝ → ℝ) (he : d ≤ e) :
    integralTo d e f e = ∫ t in d..e, f t := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le he]
  exact fun _ ht ↦ extended_eq f ht

theorem integral_start (f : ℝ → ℝ) (d e : ℝ) :
    integralTo d e f d = 0 := by simp [integralTo]

theorem integral_diff (h : ContinuousOn f (Icc d e)) (he : d ≤ e) (x : ℝ) :
    HasDerivAt (integralTo d e f) (extended d e f x) x := by
  have hg := extension_cont h he
  exact intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

theorem integral_cont (h : ContinuousOn f (Icc d e)) (he : d ≤ e) :
    Continuous (integralTo d e f) :=
  continuous_iff_continuousAt.mpr fun x ↦ (integral_diff h he x).continuousAt

theorem clock_integral (h : ContinuousOn f seg) (hq : Clock q) :
    (∫ t in (0:ℝ)..1, f (q t)*deriv q t) = ∫ t in (0:ℝ)..1, f t := by
  have hh := contDiff_one_iff_deriv.mp hq.1
  have hc := (integral_cont h zero_le_one).comp hq.1.continuous
  have hi : IntervalIntegrable (fun t ↦ f (q t)*deriv q t) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (h.comp hq.1.continuous.continuousOn hq.2.1).mul hh.2.continuousOn
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt ((integralTo 0 1 f) ∘ q) (f (q t)*deriv q t) t := by
    have hv := integral_diff h zero_le_one (q t)
    rw [extended_eq f (hq.2.1 (Ioo_subset_Icc_self ht))] at hv
    exact hv.comp t (hh.1 t).hasDerivAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc.continuousOn hd hi]
  simp only [Function.comp_apply,hq.2.2.1,hq.2.2.2.1,integral_start,sub_zero]
  exact integral_end f zero_le_one

#print axioms extension_cont
#print axioms extended_eq
#print axioms integral_end
#print axioms integral_start
#print axioms integral_diff
#print axioms integral_cont
#print axioms clock_integral
end Helmholtz.Simple.Rigidity
end
