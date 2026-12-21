import CnHarmonic

/-!
Appendix A, lines 2667–2677. The multiplier estimate compares the frequency weights before integration. In particular, the derivative directions and the orthonormal frame do not enter the final constant.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real ContDiff ComplexConjugate
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Trace

variable {ε K M : ℝ} {a b : Plane} {ρ w : Fn}

def fee (K : ℝ) := 2*(2*π)^4*K^2

theorem second_multiplier (hd : Differentiation) (hc : Convolution)
    (hw : Continuous w) (hs : HasCompactSupport w) (hr : Bump ρ)
    (hε : 0 < ε) (O : Frame) (a b : Plane) (ξ η : ℝ) :
    total O (route a (route b (smooth ρ w ε))) ξ η =
      symbol a O ξ η * (symbol b O ξ η *
        (total O ρ (ε*ξ) (ε*η) * total O w ξ η)) := by
  obtain ⟨ht,he⟩ := hc w ρ hw hs hr.smooth ε hε
  rw [hd _ (test_route ht b),hd _ ht,he]

theorem symbol_sq (ha : ‖a‖ ≤ 1) (O : Frame) (ξ η : ℝ) :
    ‖symbol a O ξ η‖^2 ≤ (2*π)^2*radial ξ η := by
  have hp : 0 ≤ radial ξ η := by unfold radial; positivity
  have he := pow_le_pow_left₀ (norm_nonneg _) (symbol_norm ha O ξ η) 2
  rwa [mul_pow,Real.sq_sqrt hp] at he

theorem bump_sq {z : ℂ} {s : ℝ} (hs : 1 ≤ s) (he : s*‖z‖ ≤ K) :
    s*‖z‖^2 ≤ K^2 := by
  have hv : ‖z‖ ≤ K := (le_mul_of_one_le_left (norm_nonneg _) hs).trans he
  rw [sq,← mul_assoc,sq]
  exact mul_le_mul he hv (norm_nonneg _) ((norm_nonneg _).trans hv)

theorem radial_le (ξ η : ℝ) : 1+|η| ≤ 2*Real.sqrt (radial ξ η) := by
  have hp : 0 ≤ radial ξ η := by unfold radial; positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hp,radial]
  nlinarith only [sq_abs η,sq_nonneg ξ,sq_nonneg (1-|η|),sq_nonneg η]

theorem multiplier_bound (hd : Differentiation) (hc : Convolution)
    (hw : Continuous w) (hs : HasCompactSupport w) (hr : Bump ρ)
    (hbump : ∀ (O : Frame) (ξ η : ℝ), (1+|η|)*‖total O ρ ξ η‖ ≤ K)
    (hε : 0 < ε) (O : Frame) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (ξ η : ℝ) :
    weight ε η * ‖total O (route a (route b (smooth ρ w ε))) ξ η‖^2 ≤
      fee K * energy5 O w η ξ := by
  have hq := hbump O (ε*ξ) (ε*η)
  rw [abs_mul,abs_of_pos hε] at hq
  have hη : 1 ≤ 1+ε*|η| := le_add_of_nonneg_right (by positivity)
  have hF := bump_sq hη hq
  have hp : 0 ≤ radial ξ η := by unfold radial; positivity
  rw [second_multiplier hd hc hw hs hr hε]
  simp only [weight,norm_mul,mul_pow]
  calc
    _ = (1+|η|) * (‖symbol a O ξ η‖^2 * (‖symbol b O ξ η‖^2 *
          ((1+ε*|η|)*‖total O ρ (ε*ξ) (ε*η)‖^2 * ‖total O w ξ η‖^2))) := by ring
    _ ≤ (2*Real.sqrt (radial ξ η))*((2*π)^2*radial ξ η *
        ((2*π)^2*radial ξ η * (K^2 * ‖total O w ξ η‖^2))) := by
      exact mul_le_mul (radial_le ξ η)
        (mul_le_mul (symbol_sq ha O ξ η)
          (mul_le_mul (symbol_sq hb O ξ η)
            (mul_le_mul_of_nonneg_right hF (sq_nonneg _)) (by positivity) (by positivity))
          (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = _ := by unfold energy5 fee; ring

theorem envelope_bound (hP : Plancherel) (hS : PartialSchwartz)
    (hd : Differentiation) (hc : Convolution) (hw : Continuous w)
    (hs : HasCompactSupport w) (hr : Bump ρ) (h₅ : Hfive w M)
    (hbump : ∀ (O : Frame) (ξ η : ℝ), (1+|η|)*‖total O ρ ξ η‖ ≤ K)
    (hε : 0 < ε) (he : ε ≤ 1) (O : Frame) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    (∫ x, envelope (vertical O (route a (route b (smooth ρ w ε)))) ε x) ≤
      fee K * M^2 := by
  let f := route a (route b (smooth ρ w ε))
  have ht : test f := test_route (test_route (hc w ρ hw hs hr.smooth ε hε).1 b) a
  have hF : 0 ≤ fee K := by unfold fee; positivity
  obtain ⟨h₁,h₂,h₃⟩ := h₅.slices O
  rw [envelope_mass hP (hS _ ht O) hε he]
  apply le_trans _ (mul_le_mul_of_nonneg_left h₃ hF)
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg ?_ (h₂.const_mul _) ?_
  · exact Eventually.of_forall (fun η ↦ mul_nonneg (weight_pos hε η).le
      (integral_nonneg (fun _ ↦ sq_nonneg _)))
  filter_upwards [h₁] with η hi
  rw [← integral_const_mul,← integral_const_mul]
  refine integral_mono_of_nonneg ?_ (hi.const_mul _) ?_
  · exact Eventually.of_forall (fun _ ↦ mul_nonneg (weight_pos hε η).le (sq_nonneg _))
  exact Eventually.of_forall fun ξ ↦ multiplier_bound hd hc hw hs hr hbump hε O ha hb ξ η

#print axioms second_multiplier
#print axioms symbol_sq
#print axioms bump_sq
#print axioms radial_le
#print axioms multiplier_bound
#print axioms envelope_bound

end Helmholtz.Concentration.Shortening.Rounding.Trace
end
