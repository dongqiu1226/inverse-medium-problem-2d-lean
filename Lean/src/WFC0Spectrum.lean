import WFC0Modulation
import WFC0Moment

/-! Real N and the actual compactly supported window. No frequency cut
is imposed on the window itself. -/
noncomputable section
open Set Filter MeasureTheory Helmholtz.Data
open scoped Real SchwartzMap FourierTransform ContDiff
namespace Helmholtz.Critical.WFC0

def ripple (χ : Plane → ℝ) (N : ℝ) (x : Plane) : ℂ :=
  (χ x : ℂ) * (Real.cos (N*x 1) : ℂ)

theorem midpoint (u v : ℂ) : ‖(u+v)/2‖^2 ≤ (‖u‖^2 + ‖v‖^2)/2 := by
  rw [norm_div,Complex.norm_ofNat]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  nlinarith [sq_nonneg (‖u‖-‖v‖)]

theorem spectrum_tail (χ : Plane → ℝ) (hs : HasCompactSupport χ)
    (hc : ContDiff ℝ ∞ χ) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 0 < N →
      Integrable (fun ξ : Plane => ‖𝓕 (ripple χ N) ξ‖^2) volume ∧
      (N/(6*π))^d * (∫ ξ in outside (N/(2*π)), ‖𝓕 (ripple χ N) ξ‖^2) ≤ C := by
  have h : HasCompactSupport (fun x => (χ x : ℂ)) :=
    hs.comp_left (g:=Complex.ofReal) (by simp)
  let f := h.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hc)
  let g : 𝓢(Plane,ℂ) := 𝓕 f
  let C := ∫ ξ : Plane, ‖ξ‖^d * ‖g ξ‖^2
  refine ⟨C,integral_nonneg (fun _ => by positivity),?_⟩
  intro N hN
  let t := N/(2*π)
  let v := center N
  have ht : 0 ≤ t := by unfold t; positivity
  have hv : ‖v‖ = t := center_norm hN.le
  let F (w ξ : Plane) := ‖g (ξ-w)‖^2
  have hi (w : Plane) : Integrable (F w) volume :=
    (square_integrable g).comp_sub_right w
  have hb := ((hi v).add (hi (-v))).div_const 2
  have he (ξ : Plane) : ‖𝓕 (ripple χ N) ξ‖^2 ≤ (F v ξ + F (-v) ξ)/2 := by
    change ‖𝓕 (fun z => f z * (Real.cos (N*z 1) : ℂ)) ξ‖^2 ≤ _
    rw [modulation _ f.integrable]
    exact midpoint _ _
  have hi' : Integrable (fun ξ : Plane => ‖𝓕 (ripple χ N) ξ‖^2) volume := by
    have hr : Continuous (𝓕 (ripple χ N)) := by
      have heq : 𝓕 (ripple χ N) = fun ξ => (g (ξ-v) + g (ξ- -v))/2 :=
        funext (modulation _ f.integrable N)
      rw [heq]
      exact ((g.continuous.comp (continuous_id.sub continuous_const)).add
        (g.continuous.comp (continuous_id.sub continuous_const))).div_const _
    refine hb.mono' (hr.norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact he ξ
  refine ⟨hi',?_⟩
  rw [show N/(6*π) = t/3 by unfold t; ring]
  apply le_trans (mul_le_mul_of_nonneg_left
    (integral_mono (hi'.integrableOn (s:=outside t)) hb.integrableOn he)
    (pow_nonneg (div_nonneg ht (by norm_num)) d))
  change (t/3)^d * (∫ ξ in outside t, (F v ξ + F (-v) ξ)/2) ≤ C
  rw [integral_div,integral_add (hi v).integrableOn (hi (-v)).integrableOn,
    ← mul_div_assoc,mul_add]
  have h₁ : (t/3)^d * (∫ ξ in outside t, F v ξ) ≤ C :=
    translated_tail g d ht v hv
  have h₂ : (t/3)^d * (∫ ξ in outside t, F (-v) ξ) ≤ C :=
    translated_tail g d ht (-v) (by rwa [norm_neg])
  linarith

#print axioms midpoint
#print axioms spectrum_tail
end Helmholtz.Critical.WFC0
end

