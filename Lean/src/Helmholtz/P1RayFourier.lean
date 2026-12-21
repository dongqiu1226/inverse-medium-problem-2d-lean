import Helmholtz.Data

/-!
Class C, Lemma 5.5, source/main.tex lines 1667–1672.
For compactly supported L² contrasts the L² Fourier transform agrees a.e.
with the integral and with testing against translated transformed cutoffs.
-/
noncomputable section
namespace Helmholtz.P1RayFourier
open Helmholtz.Data MeasureTheory FourierTransform SchwartzMap Real
open scoped ContDiff ComplexConjugate
abbrev Wave := Lp (α := Plane) ℂ 2

theorem integral_rep (w : Wave) (hw : Integrable (⇑w) volume) :
    ⇑(𝓕 w : Wave) =ᵐ[volume] 𝓕 (⇑w) := by
  have hc : Continuous (𝓕 (⇑w)) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ Plane)
      Real.continuous_fourierChar continuous_inner hw
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 w)).locallyIntegrable (by norm_num)) hc.locallyIntegrable ?_
  intro g gd gc
  have hg : HasCompactSupport (Complex.ofRealCLM ∘ g) := gc.comp_left rfl
  have hd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let t := hg.toSchwartzMap hd
  calc
    _ = Lp.toTemperedDistribution (𝓕 w) t := by simp [t]
    _ = ∫ x, (𝓕 t) x • w x := by
      rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
        Lp.toTemperedDistribution_apply]
    _ = ∫ x, t x • 𝓕 (⇑w) x := by
      simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
        (L := innerₗ Plane) Real.continuous_fourierChar continuous_inner t.integrable hw
    _ = _ := by simp [t]

def cutoff : ContDiffBump (0 : Plane) := ⟨1, 2, by norm_num, by norm_num⟩

def modulated (ξ x : Plane) : ℂ :=
  (cutoff x : ℂ) * Complex.exp ((↑(2 * π * inner ℝ x ξ)) * Complex.I)

theorem modulated_smooth (ξ : Plane) : ContDiff ℝ ∞ (modulated ξ) := by
  have hd : ContDiff ℝ ∞ (⇑cutoff) := cutoff.contDiff
  change ContDiff ℝ ∞ (fun x => Complex.ofRealCLM (cutoff x) *
    Complex.exp (Complex.ofRealCLM (2 * π * inner ℝ x ξ) * Complex.I))
  have hi : ContDiff ℝ ∞ (fun x => inner ℝ x ξ) := contDiff_id.inner ℝ contDiff_const
  exact (Complex.ofRealCLM.contDiff.comp hd).mul
    (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul hi)).mul contDiff_const))

theorem modulated_support (ξ : Plane) : HasCompactSupport (modulated ξ) :=
  (cutoff.hasCompactSupport.comp_left (g := Complex.ofRealCLM) rfl).mul_right

def window (ξ : Plane) := (modulated_support ξ).toSchwartzMap (modulated_smooth ξ)

theorem window_shift (ξ η : Plane) : 𝓕 (window ξ) η = 𝓕 (window 0) (η-ξ) := by
  rw [fourier_coe, fourier_coe, Real.fourier_eq', Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with x
  change _ • modulated ξ x = _ • modulated 0 x
  simp only [modulated, inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, mul_one, smul_eq_mul, inner_sub_right]
  rw [mul_left_comm, ← Complex.exp_add, mul_comm (cutoff x : ℂ)]
  congr 2
  push_cast
  ring

def InUnit (w : Wave) := ∀ᵐ x ∂(volume : Measure Plane), 1 ≤ ‖x‖ → w x = 0

theorem unit_integrable {w : Wave} (hw : InUnit w) : Integrable (⇑w) volume := by
  have hi := ((Lp.memLp w).locallyIntegrable (by norm_num)).integrableOn_isCompact
    (isCompact_closedBall (0:Plane) 1)
  apply hi.integrable_of_ae_notMem_eq_zero
  filter_upwards [hw] with x hx
  intro hn
  exact hx (by simpa using (not_le.mp (by simpa using hn : ¬ ‖x‖ ≤ 1)).le)

theorem window_test {w : Wave} (hw : InUnit w) :
    ∀ᵐ ξ ∂(volume : Measure Plane), (𝓕 w) ξ =
      inner ℂ ((𝓕 (window ξ)).toLp 2) (𝓕 w) := by
  filter_upwards [integral_rep w (unit_integrable hw)] with ξ hξ
  rw [hξ, ← SchwartzMap.toLp_fourier_eq, Lp.inner_fourier_eq,
      L2.inner_def, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [hw, (window ξ).coeFn_toLp 2] with x hx ht
  rw [ht, RCLike.inner_apply]
  by_cases h : 1 ≤ ‖x‖
  · simp [hx h]
  have one : cutoff x = 1 := cutoff.one_of_mem_closedBall
    (by rw [Metric.mem_closedBall, dist_zero_right]; exact (lt_of_not_ge h).le)
  change _ • w x = w x * conj (modulated ξ x)
  simp only [modulated, one, Complex.ofReal_one, one_mul, smul_eq_mul, ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [mul_comm (w x)]
  congr 2
  push_cast
  ring

#print axioms integral_rep
#print axioms modulated_smooth
#print axioms modulated_support
#print axioms window_shift
#print axioms unit_integrable
#print axioms window_test
end Helmholtz.P1RayFourier
end
