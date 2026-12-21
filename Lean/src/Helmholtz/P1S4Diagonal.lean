import Helmholtz.P1S4Shell

/-! Lemma 4.4, C. Reflected time product reduced to a common
energy by Fourier inversion, then pulled back to the first plane. -/
noncomputable section
open Set MeasureTheory FourierTransform Helmholtz.Data
open scoped Real
namespace Helmholtz.P1S4Radial

variable {m n l R : ℝ} {f g : Plane → ℂ}

theorem diagonal (hm : 0 < m) (hn : 0 < n)
    (hf : Annular f l R) (hg : Annular g l R) :
    (∫ t, wave m f t * wave n g (-t)) =
      ∫ E, shell m f E * shell n g E := by
  have h₁ : Integrable (shell m f) := (hf.shell_smooth hm).continuous.integrable_of_hasCompactSupport (hf.shell_compact hm)
  have h₂ : Integrable (shell n g) := (hg.shell_smooth hn).continuous.integrable_of_hasCompactSupport (hg.shell_compact hn)
  let G := (hg.shell_compact hn).toSchwartzMap (hg.shell_smooth hn)
  have h₃ : Integrable (𝓕⁻ (shell n g)) := by
    change Integrable (𝓕⁻ (⇑G))
    rw [← SchwartzMap.fourierInv_coe]
    exact (𝓕⁻ G).integrable
  have h₄ : Integrable (𝓕 (shell n g)) := by
    change Integrable (𝓕 (⇑G))
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 G).integrable
  simp_rw [hf.wave_fourier hm,hg.wave_fourier hn,← Real.fourierInv_eq_fourier_neg]
  rw [TwoTimes.bilinear_swap h₁ h₃,(hg.shell_smooth hn).continuous.fourier_fourierInv_eq h₂ h₄]

theorem pullback (hm : 0 < m) (hn : 0 < n)
    (hf : Annular f l R) (hg : Annular g l R) :
    (∫ t, wave m f t * wave n g (-t)) =
      ∫ ξ, f ξ * shell n g (‖ξ‖^2/m) := by
  rw [diagonal hm hn hf hg]
  let G := fun ξ : Plane => shell n g (‖ξ‖^2/m)
  have hc : Continuous G := (hg.shell_smooth hn).continuous.comp (by fun_prop)
  have hk : HasCompactSupport (fun ξ => f ξ * G ξ) := hf.compact.mul_right
  rw [shell_integral hm (fun ξ => f ξ * shell n g (‖ξ‖^2/m))
    (hf.smooth.continuous.mul hc) hk]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0:ℝ))
    (f := fun E => shell m f E * shell n g E) ?_]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro E hE
    have hv (θ : ℝ) : ‖ray (Real.sqrt (m*E)) θ‖^2/m = E := by
      rw [ray_norm,sq_abs,Real.sq_sqrt (mul_pos hm hE).le,mul_div_cancel_left₀ _ hm.ne']
    simp only [shell,hv,integral_mul_const]
    ring
  · intro E hE
    have hzero : shell m f E = 0 := by
      by_contra hne
      exact hE ((div_pos (sq_pos_of_pos hf.lower) hm).trans_le (hf.shell_bounds hm E hne).1)
    simp [hzero]

#print axioms diagonal
#print axioms pullback
end Helmholtz.P1S4Radial
end
