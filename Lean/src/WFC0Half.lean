import WFC0Spectrum

/-! TeX 2616–2634. Plancherel and a first moment suffice for the
half-norm condition. No cutoff estimate is passed as an assumption. -/
noncomputable section
open Filter MeasureTheory Helmholtz.Data
open scoped Real FourierTransform SchwartzMap ContDiff
namespace Helmholtz.Critical.WFC0

def shell (N : ℝ) := (outside (N/(2*π)))ᶜ

theorem ripple_parseval {χ : Plane → ℝ} (hs : HasCompactSupport χ)
    (hc : ContDiff ℝ ∞ χ) (N : ℝ) :
    (∫ ξ : Plane, ‖𝓕 (ripple χ N) ξ‖^2) =
      ∫ x : Plane, (χ x * Real.cos (N*x 1))^2 := by
  have hh : HasCompactSupport (ripple χ N) := by
    have h : HasCompactSupport (fun x => (χ x : ℂ)) :=
      hs.comp_left (g:=Complex.ofReal) (by simp)
    exact h.mul_right
  have hd : ContDiff ℝ ∞ (ripple χ N) := by
    exact (Complex.ofRealCLM.contDiff.comp hc).mul (Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_cos.comp (contDiff_const.mul
        (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).contDiff)))
  refine (SchwartzMap.integral_norm_sq_fourier (hh.toSchwartzMap hd)).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change ‖(χ x : ℂ) * (Real.cos (N*x 1) : ℂ)‖^2 = _
  rw [← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem half_mass {χ : Plane → ℝ} (hs : HasCompactSupport χ)
    (hc : ContDiff ℝ ∞ χ) {c : ℝ} (hp : 0 < c)
    (hm : ∀ᶠ N : ℝ in atTop, c^2 ≤ ∫ x : Plane, (χ x * Real.cos (N*x 1))^2) :
    ∀ᶠ N : ℝ in atTop,
      (∫ x : Plane, (χ x * Real.cos (N*x 1))^2) / 4 ≤
        ∫ ξ in shell N, ‖𝓕 (ripple χ N) ξ‖^2 := by
  obtain ⟨C,_,ht⟩ := spectrum_tail χ hs hc 1
  have hlim : Tendsto (fun N : ℝ => N/(6*π)*(c^2/2)) atTop atTop :=
    (tendsto_id.atTop_div_const (by positivity : 0 < 6*π)).atTop_mul_const
      (by positivity : 0 < c^2/2)
  filter_upwards [hm, eventually_gt_atTop (0:ℝ), hlim.eventually (eventually_ge_atTop C)]
    with N hN hn hC
  obtain ⟨hi,hu⟩ := ht N hn
  rw [pow_one] at hu
  have hsmall := le_of_mul_le_mul_left (hu.trans hC) (by positivity : 0 < N/(6*π))
  have hs' : MeasurableSet (outside (N/(2*π))) :=
    (isOpen_lt continuous_norm continuous_const |>.union
      (isOpen_lt continuous_const continuous_norm)).measurableSet
  have he := (integral_add_compl hs' hi).trans (ripple_parseval hs hc N)
  unfold shell
  linarith [sq_nonneg c]

#print axioms ripple_parseval
#print axioms half_mass
end Helmholtz.Critical.WFC0
end

