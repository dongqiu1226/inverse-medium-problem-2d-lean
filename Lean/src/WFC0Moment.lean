import Helmholtz.Data

/-! TeX 2242–2248. Angular frequency is 2π times the Mathlib frequency.
All shifts and radii are real. The two signs use the same moment. -/
noncomputable section
open Set MeasureTheory Helmholtz.Data
open scoped Real SchwartzMap FourierTransform
namespace Helmholtz.Critical.WFC0

def outside (t : ℝ) := {ξ : Plane | ‖ξ‖ < 2*t/3 ∨ 4*t/3 < ‖ξ‖}

theorem away {ξ v : Plane} {t : ℝ} (hv : ‖v‖ = t) (h : ξ ∈ outside t) :
    t/3 ≤ ‖ξ-v‖ := by
  rcases h with h|h
  · linarith [norm_sub_norm_le v ξ, norm_sub_rev v ξ]
  · linarith [norm_sub_norm_le ξ v]

theorem moment_integrable (f : 𝓢(Plane,ℂ)) (d : ℕ) :
    Integrable (fun ξ => ‖ξ‖^d * ‖f ξ‖^2) volume := by
  have h := (f.integrable_pow_mul volume d).mul_const (SchwartzMap.seminorm ℂ 0 0 f)
  refine h.mono' (by fun_prop) (Filter.Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ f ξ) (by positivity)

theorem square_integrable (f : 𝓢(Plane,ℂ)) :
    Integrable (fun ξ => ‖f ξ‖^2) volume := by
  simpa only [pow_zero,one_mul] using moment_integrable f 0

theorem translated_tail (f : 𝓢(Plane,ℂ)) (d : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (v : Plane) (hv : ‖v‖ = t) :
    (t/3)^d * (∫ ξ in outside t, ‖f (ξ-v)‖^2) ≤
      ∫ ξ, ‖ξ‖^d * ‖f ξ‖^2 := by
  let g := fun ξ : Plane => ‖ξ‖^d * ‖f ξ‖^2
  have hi : Integrable (fun ξ => g (ξ-v)) volume :=
    (moment_integrable f d).comp_sub_right v
  rw [← integral_const_mul]
  calc
    _ ≤ ∫ ξ in outside t, g (ξ-v) := by
      apply setIntegral_mono_on
        (((square_integrable f).comp_sub_right v).const_mul _).integrableOn hi.integrableOn
      · exact (isOpen_lt continuous_norm continuous_const |>.union
          (isOpen_lt continuous_const continuous_norm)).measurableSet
      · intro ξ hξ
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (away hv hξ) d)
          (sq_nonneg _)
    _ ≤ ∫ ξ, g (ξ-v) := setIntegral_le_integral hi
      (Filter.Eventually.of_forall fun ξ => by unfold g; positivity)
    _ = _ := integral_sub_right_eq_self g v

#print axioms away
#print axioms moment_integrable
#print axioms square_integrable
#print axioms translated_tail
end Helmholtz.Critical.WFC0
end
