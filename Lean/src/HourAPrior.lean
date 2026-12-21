import HourAFrequency

/-!
The two coefficient priors give the same order of error after
multiplication by a low column. For the endpoint Sobolev prior the
error is measured in L². For C¹,¹ the estimate is pointwise.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Elliptic
open MeasureTheory Filter FourierTransform
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.EscapeGraph (scaled physicalFrame)
open Helmholtz.Concentration.Virial (Coefficient)
open scoped Real ComplexConjugate SchwartzMap ContDiff

variable {f : Function2} {n : Plane → ℝ} {A b B C D h : ℝ} {K J : 𝓢(Plane,ℂ)}

theorem even_cut (hb : 0 < b) :
    ∃ J : 𝓢(Plane,ℂ), FrequencyCut J b ∧ (∀ x, J (-x) = J x) ∧ (∫ x, J x) = 1 := by
  obtain ⟨β,hβ⟩ := plateau_exists hb (show b < 2*b by linarith)
  let m := fun ξ => (β (scaled 1 ξ):ℂ)
  have hk : HasCompactSupport m := filter_compact (show flatCut β b from hβ) zero_lt_one
  have hc : ContDiff ℝ ∞ m :=
    Complex.ofRealCLM.contDiff.comp (hβ.1.comp (show ContDiff ℝ ∞ (scaled 1) by unfold scaled; fun_prop))
  let M := hk.toSchwartzMap hc
  let J : 𝓢(Plane,ℂ) := 𝓕⁻ M
  have hf (ξ) : 𝓕 J ξ = m ξ := by unfold J; rw [fourier_fourierInv_eq]; rfl
  have h₀ : m 0 = 1 := by simp [m,scaled,hβ.2.2.2.1 0 (by simpa using hb.le)]
  refine ⟨J,⟨?_,?_,?_⟩,?_,?_⟩
  · intro ξ hx
    simp [hf,m,hβ.2.2.2.1 _ hx]
  · intro ξ hx
    simp [hf,m,hβ.2.2.2.2 _ hx.le]
  · intro ξ
    obtain ⟨ha,hb⟩ := hβ.2.1 (scaled 1 ξ)
    rw [hf]
    unfold m
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_of_nonneg
      (sub_nonneg.mpr hb)]
    exact sub_le_self _ ha
  · intro x
    have hm (ξ : Plane) : M (-ξ) = M ξ := by
      change m (-ξ) = m ξ
      simp [m,scaled,hβ.2.2.1]
    change 𝓕⁻ M (-x) = 𝓕⁻ M x
    simp only [SchwartzMap.fourierInv_coe,Real.fourierInv_eq']
    conv_rhs => rw [← integral_neg_eq_self _ volume]
    simp only [hm,inner_neg_left,inner_neg_right]
  · have h := (hf 0).trans h₀
    rw [SchwartzMap.fourier_coe,Real.fourier_eq'] at h
    simpa using h

theorem profile_regular (hc : Continuous n) (he : ∀ x, 1 < ‖x‖ → n x = 1) :
    Regular (profile n) := by
  refine Regular.compact (Complex.continuous_ofReal.comp (hc.sub continuous_const)) ?_
  refine HasCompactSupport.intro (isCompact_closedBall (0:Plane) 1) ?_
  intro x hx
  simp [profile,he x (by simpa [Metric.mem_closedBall] using hx)]

theorem point_defect (hn : Coefficient n D) (hp : Regular (profile n))
    (he : ∀ z, J (-z) = J z) (hm : (∫ z, J z) = 1) (h : ℝ) (x : Plane) :
    ‖high J h (profile n) x‖ ≤ moment J 2 * D * h^2 := by
  let g (z : Plane) := J z * ((central n x (h • z) - n x:ℝ):ℂ)
  let F (t : ℝ) (z : Plane) := J z * profile n (x+(-t) • z)
  have hi (t) : Integrable (F t) := average_point J t hp.1 hp.2.2.choose_spec x
  have hf : (∫ z, F (-h) z) = ∫ z, F h z := by
    rw [← integral_neg_eq_self (F h)]
    simp only [F,he,smul_neg,neg_smul,neg_neg]
  have heq : g = (fun z => (F h z + F (-h) z) / 2 - J z * profile n x) := by
    funext z
    simp only [g,F,central,profile,neg_neg,neg_smul,sub_eq_add_neg]
    push_cast
    ring
  have hform : (∫ z, g z) = average J h (profile n) x - profile n x := by
    rw [heq]
    erw [integral_sub (((hi h).add (hi (-h))).div_const 2) (J.integrable.mul_const _),
      integral_div,integral_add (hi h) (hi (-h)),hf,integral_mul_const,hm,one_mul]
    change (_ + _) / 2 - _ = (∫ z, F h z) - _
    ring
  rw [high,Pi.sub_apply,norm_sub_rev,← hform,moment,← integral_mul_const,← integral_mul_const]
  refine norm_integral_le_of_norm_le (((J.integrable_pow_mul volume 2).mul_const D).mul_const _) ?_
  filter_upwards with z
  unfold g
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (central_error hn x (h • z)) (norm_nonneg _)).trans_eq ?_
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem sobolev_defect (hn : Sobolev52 n D) (hp : Regular (profile n))
    (hj : FrequencyCut J b) (hb : 1 ≤ b) (hh : 0 < h) :
    Size (high J h (profile n)) (D*h^2) := by
  obtain ⟨v,w,hv,hw,hD⟩ := hn
  have hf : (fun ξ => physicalFrame v ξ) =ᵐ[volume] 𝓕 (profile n) := by
    filter_upwards [fourier_ae v (hp.2.1.congr hv.symm)] with ξ hξ
    exact hξ.trans (Real.fourier_congr_ae hv ξ)
  let g (ξ : Plane) := ((bracket ξ ^ (5/2:ℝ) : ℝ) : ℂ) * 𝓕 (profile n) ξ
  have hg : Size g D := by
    refine ⟨w,?_,hD⟩
    filter_upwards [hw,hf] with ξ he he'
    rw [he,he']
  have hr := hp.high_mem J h
  apply Size.back _ hr
  rw [mul_comm D]
  refine hg.scale hr.fourier (sq_nonneg h) ?_
  intro ξ
  dsimp only [g]
  rw [high_fft hp,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (show 0 ≤ bracket ξ from Real.sqrt_nonneg _) _),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  by_cases hx : ‖scaled h ξ‖ ≤ b
  · rw [symbol_zero hj hx,norm_zero]
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  have h₀ : 1 ≤ bracket ξ := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖scaled 1 ξ‖])
  have hl : ‖scaled h ξ‖ = h * ‖scaled 1 ξ‖ := by
    rw [show scaled h ξ = h • scaled 1 ξ by rw [← scaled_comp]; unfold scaled; rw [smul_comm],
      norm_smul,Real.norm_of_nonneg hh.le]
  refine (hj.2.2 _).trans ?_
  calc
    1 ≤ ‖scaled h ξ‖^2 := one_le_pow₀ (hb.trans (le_of_not_ge hx))
    _ ≤ h^2 * bracket ξ^2 := by
      rw [hl,mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (bracket_dominates _) 2) (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
               rw [← Real.rpow_two]
               exact Real.rpow_le_rpow_of_exponent_le h₀ (by norm_num)) (sq_nonneg _)

end Helmholtz.Nontrapping.ShellGain.Elliptic
end
