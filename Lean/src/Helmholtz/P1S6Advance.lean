import Helmholtz.P1S6Local

/-! Section 6. One-sided propagation from a section to any intermediate section. -/
noncomputable section
open scoped ContDiff Real
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

variable {ψ f : ℝ → ℂ} {l ξ R t : ℝ}

theorem forward_transport (l : ℝ) (hf : Test f) (ht : t ∈ Icc (0:ℝ) π)
    (hR : 0 ≤ R) (hs : ∀ s ∈ Icc (0:ℝ) π, ‖forced l f s‖ ≤ R) :
    ‖forward l f t‖ ≤ R*π + ‖forward l f 0‖ := by
  have hh := norm_image_sub_le_of_norm_deriv_le_segment' (a:=0) (b:=π) (C:=R)
    (f:=fun s => wave l s * forward l f (0+s)) (f':=fun s => wave l s * forced l f (0+s))
    (fun s _ => (driven_deriv l hf.smooth 0 s).hasDerivWithinAt)
    (fun s h => by rw [norm_mul,wave_norm,one_mul,zero_add]; exact hs s (Ico_subset_Icc_self h))
    t ht
  rw [zero_add,zero_add,show wave l 0 = 1 by simp [wave],one_mul,sub_zero] at hh
  have hu := norm_sub_norm_le (wave l t * forward l f t) (forward l f 0)
  rw [norm_mul,wave_norm,one_mul] at hu
  exact sub_le_iff_le_add.mp (hu.trans (hh.trans (mul_le_mul_of_nonneg_left ht.2 hR)))

theorem Test.advance (hf : Test f) (hψ : Test ψ) (hξ : 0 ≤ ξ) (hl : 0 ≤ l)
    (ht : t ∈ Icc (0:ℝ) π) (hR : 0 ≤ R)
    (hs : ∀ s ∈ Icc (0:ℝ) π, ‖slide ξ ψ (forced l f) s‖ ≤ R) :
    ξ * ‖slide ξ ψ f t‖ ≤ R*π + (ξ+l)*‖slide ξ ψ f 0‖ +
      ‖slide ξ (deriv ψ) f 0‖ + ‖slide ξ (deriv ψ) f t‖ := by
  have hh := forward_transport l (hf.slide_test ξ hψ) ht hR
    (by rw [hf.slide_forced l ξ hψ]; exact hs)
  rw [hf.slide_forward l ξ hψ,hf.slide_forward l ξ hψ] at hh
  have ha := norm_sub_norm_le (Complex.I * ((ξ+l:ℝ):ℂ) * slide ξ ψ f t) (slide ξ (deriv ψ) f t)
  have hb := norm_sub_le (Complex.I * ((ξ+l:ℝ):ℂ) * slide ξ ψ f 0) (slide ξ (deriv ψ) f 0)
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg hξ hl)] at ha hb
  linarith [mul_nonneg hl (norm_nonneg (slide ξ ψ f t))]

theorem Patch.slide_modal {w : ℝ × ℝ → ℂ} (hw : Patch w) (ξ : ℝ) (hψ : Test ψ)
    (q : ℝ) (m : ℕ) (t : ℝ) :
    slide ξ ψ (modal (mode q m) w) t = moment (row ξ ψ (travel t w)) (mode q m) :=
  ((hw.travel_patch t).modal_row ξ hψ
    (show ContDiff ℝ ∞ (mode q m) from ladder_smooth _ _)).symm

#print axioms forward_transport
#print axioms Test.advance
#print axioms Patch.slide_modal
end Helmholtz.Instability.P1Strip
