import Helmholtz.P1S6Delta

/-! Section 6. One frequency of the actual half-turn defect against every guided mode. -/
noncomputable section
open scoped ContDiff Real
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

variable {ψ f g : ℝ → ℂ} {w : ℝ × ℝ → ℂ} {q ξ : ℝ} {m : ℕ}

theorem slice_sub (ξ : ℝ) (hψ : Test ψ) (hf : Continuous f) (hg : Continuous g) :
    slice ξ ψ (fun x => f x - g x) = slice ξ ψ f - slice ξ ψ g := by
  unfold slice
  simp_rw [mul_sub]
  exact integral_sub ((kernel_test ξ hψ).product_integrable hf)
    ((kernel_test ξ hψ).product_integrable hg)

theorem slice_defect (l ξ : ℝ) (hψ : Test ψ) (hf : Continuous f) :
    slice ξ ψ (defect l f) = defect l (slide ξ ψ f) 0 := by
  unfold defect
  rw [slice_sub ξ hψ (f:=fun x => f (x+π)) (g:=fun x => wave (-l) π * f x)
    (hf.comp (continuous_id.add continuous_const)) (continuous_const.mul hf),slice_scale]
  simp [slide]

theorem Patch.delta_moment (hw : Patch w) (q ξ : ℝ) (m : ℕ) (hψ : Test ψ) :
    ‖moment (row ξ ψ (delta q w)) (mode q m)‖ =
      ‖defect (q-m) (slide ξ ψ (modal (mode q m) w)) 0‖ := by
  have he : ContDiff ℝ ∞ (mode q m) := ladder_smooth _ _
  rw [(hw.delta_patch q).modal_row ξ hψ he,hw.modal_delta,slice_scale,
    slice_defect _ _ hψ (hw.modal_test he).smooth.continuous,norm_mul,norm_pow,
    norm_neg,norm_one,one_pow,one_mul]

theorem Patch.mode_step_bound (hw : Patch w) (hψ : Test ψ) (hξ : 0 ≤ ξ) (hm : (m:ℝ) < q)
    {R : ℝ} (hs : ∀ t ∈ Icc (0:ℝ) π,
      ‖moment (row ξ ψ (travel t (helm q w))) (mode q m)‖ ≤ R) :
    ξ * ‖moment (row ξ ψ (delta q w)) (mode q m)‖ ≤ R*π +
      ‖moment (row ξ (deriv ψ) (delta q w)) (mode q m)‖ := by
  have he : ContDiff ℝ ∞ (mode q m) := ladder_smooth _ _
  rw [hw.delta_moment q ξ m hψ,hw.delta_moment q ξ m hψ.d]
  apply (hw.modal_test he).transport hψ hξ (sub_nonneg.mpr hm.le)
  intro t ht
  rw [← hw.modal_helm hm]
  have hh := hs t ht
  rw [((hw.helm_test q).travel_patch t).modal_row ξ hψ he] at hh
  exact hh

#print axioms slice_sub
#print axioms slice_defect
#print axioms Patch.delta_moment
#print axioms Patch.mode_step_bound
end Helmholtz.Instability.P1Strip
