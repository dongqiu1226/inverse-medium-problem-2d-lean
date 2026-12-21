import Helmholtz.P1S4Ends
import Helmholtz.P1S4Sieve

/-! Lemma 4.7, C. Pointwise and L¹ budgets for spatially
localized factors and Fourier-filtered inputs. -/
noncomputable section
open Set MeasureTheory FourierTransform Helmholtz.Data Helmholtz.P1S4Mode
open Helmholtz.P1S4Frequency
namespace Helmholtz.P1S4Mask

structure Data (Ω : Set Plane) (U : ℝ) (f : Func) : Prop where
  measurable : Measurable f
  support : ∀ x, x ∉ Ω → f x = 0
  bound : ∀ x, ‖f x‖ ≤ U

structure Filtered (U : ℝ) (a : Func) : Prop where
  integrable : Integrable a
  bound : ∀ ξ, ‖a ξ‖ ≤ U
  mass : (∫ ξ, ‖a ξ‖) ≤ U
  continuous : Continuous (Function.uncurry (row a))

variable {Ω : Set Plane} {U V : ℝ} {a f : Func}

theorem Data.integrable (hf : Data Ω V f) (hk : IsCompact Ω) : Integrable f := by
  have h : Integrable (Ω.indicator (fun _ => V)) volume :=
    (integrable_indicator_iff hk.measurableSet).mpr (integrableOn_const hk.measure_lt_top.ne)
  refine h.mono' hf.measurable.aestronglyMeasurable ?_
  filter_upwards with x
  by_cases hx : x ∈ Ω
  · rw [indicator_of_mem hx]
    exact hf.bound x
  · simp [hx,hf.support x hx]

theorem Data.mass (hf : Data Ω V f) (hk : IsCompact Ω) :
    (∫ x, ‖f x‖) ≤ volume.real Ω * V := by
  have h : Integrable (Ω.indicator (fun _ => V)) volume :=
    (integrable_indicator_iff hk.measurableSet).mpr (integrableOn_const hk.measure_lt_top.ne)
  rw [← smul_eq_mul,← setIntegral_const,← integral_indicator hk.measurableSet]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) h ?_
  filter_upwards with x
  by_cases hx : x ∈ Ω
  · rw [indicator_of_mem hx]
    exact hf.bound x
  · simp [hx,hf.support x hx]

theorem Filtered.kernel (ha : Filtered U a) (x y : Plane) :
    ‖row a x y‖ ≤ U := (row_bound x y).trans ha.mass

theorem Filtered.test (ha : Filtered U a) (hf : Data Ω V f) (hk : IsCompact Ω) (x : Plane) :
    ‖input a f x‖ ≤ volume.real Ω * (U * V) :=
  P1S4Sieve.bound (f:=fun u => row a u x * f u) hk.measurableSet hk.measure_lt_top.ne
    (fun u hu => by simp [hf.support u hu]) (fun u _ => by
      rw [norm_mul]
      exact mul_le_mul (ha.kernel _ _) (hf.bound _) (norm_nonneg _) ((norm_nonneg _).trans (ha.bound 0)))

theorem Filtered.send (ha : Filtered U a) (hf : Data Ω V f) (hk : IsCompact Ω) (x : Plane) :
    ‖output a f x‖ ≤ volume.real Ω * (U * V) :=
  P1S4Sieve.bound (f:=fun u => row a x u * f u) hk.measurableSet hk.measure_lt_top.ne
    (fun u hu => by simp [hf.support u hu]) (fun u _ => by
      rw [norm_mul]
      exact mul_le_mul (ha.kernel _ _) (hf.bound _) (norm_nonneg _) ((norm_nonneg _).trans (ha.bound 0)))

theorem Filtered.test_measurable (ha : Filtered U a) (hf : Measurable f) :
    Measurable (input a f) := by
  have hc : Measurable (fun p : Plane × Plane => row a p.2 p.1 * f p.2) :=
    (ha.continuous.measurable.comp measurable_swap).mul (hf.comp measurable_snd)
  exact (hc.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

theorem Filtered.amplitude (ha : Filtered U a) (hf : Data Ω V f) (hk : IsCompact Ω)
    (ξ : Plane) : ‖a ξ * 𝓕⁻ f ξ‖ ≤ U * (volume.real Ω * V) := by
  rw [norm_mul,Real.fourierInv_eq_fourier_neg]
  exact mul_le_mul (ha.bound ξ) ((fourier_bound _ _).trans (hf.mass hk))
    (norm_nonneg _) ((norm_nonneg _).trans (ha.bound ξ))

#print axioms Data.integrable
#print axioms Data.mass
#print axioms Filtered.kernel
#print axioms Filtered.test
#print axioms Filtered.send
#print axioms Filtered.test_measurable
#print axioms Filtered.amplitude
end Helmholtz.P1S4Mask
end
