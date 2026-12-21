import WFC3Weight
import WFC0Spectrum

/-! TeX 2242–2248. Polynomial growth of the Sobolev norm of the same
real modulation used for the annulus estimate. -/
noncomputable section
open MeasureTheory Helmholtz.Data Helmholtz.Critical.WFC0 Filter
open scoped Real FourierTransform SchwartzMap ContDiff
namespace Helmholtz.Instability.Strip

def translationFactor := (1+2*π)^5 * 3^5

theorem translated_weight {N : ℝ} (hN : 1 ≤ N) {w : Plane} (hw : ‖w‖ ≤ N) (ξ : Plane) :
    h52Weight ξ ^ 2 ≤ translationFactor * N^5 * (1+‖ξ-w‖^5) := by
  have hn := zero_lt_one.trans_le hN
  have hx : ‖ξ‖ ≤ ‖ξ-w‖ + N := by linarith [norm_sub_norm_le ξ w]
  have hi : (1 + ‖ξ‖)^5 ≤ (3*N)^5 * (1+‖ξ-w‖^5) := by
    rcases le_total ‖ξ-w‖ 1 with h|h
    · refine (pow_le_pow_left₀ (by positivity) (show 1+‖ξ‖ ≤ 3*N by linarith) 5).trans ?_
      exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
    · refine (pow_le_pow_left₀ (by positivity) (show 1+‖ξ‖ ≤ 3*N*‖ξ-w‖ by nlinarith) 5).trans ?_
      rw [mul_pow (3*N)]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine (h52Weight_sq ξ).trans ((mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq ?_)
  unfold translationFactor
  ring

theorem ripple_integral {χ : Plane → ℝ} (hs : HasCompactSupport χ)
    (hc : ContDiff ℝ ∞ χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N →
      ∃ h : MemLp (weighted (Helmholtz.Critical.WFC0.ripple χ N)) 2 volume,
        ‖h.toLp _‖^2 ≤ C*N^5 := by
  have h : HasCompactSupport (fun x => (χ x : ℂ)) :=
    hs.comp_left (g:=Complex.ofReal) (by simp)
  let f := h.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hc)
  let g : 𝓢(Plane,ℂ) := 𝓕 f
  let M (x : Plane) := (1+‖x‖^5) * ‖g x‖^2
  have hi : Integrable M volume := by
    simp only [M,add_mul,one_mul]
    exact (square_integrable g).add (moment_integrable g 5)
  have hm : 0 ≤ ∫ x, M x := integral_nonneg fun x => by unfold M;positivity
  have ht : 0 ≤ translationFactor := by unfold translationFactor;positivity
  refine ⟨translationFactor * ∫ x, M x, mul_nonneg ht hm, fun N hN => ?_⟩
  have hn := zero_lt_one.trans_le hN
  let v := center N
  let q := Helmholtz.Critical.WFC0.ripple χ N
  have hv : ‖v‖ ≤ N :=
    (center_norm hn.le).trans_le (div_le_self hn.le (by linarith [Real.pi_gt_three]))
  let B (ξ : Plane) := translationFactor*N^5 * ((M (ξ-v) + M (ξ- -v))/2)
  have hb : Integrable B volume :=
    (((hi.comp_sub_right v).add (hi.comp_sub_right (-v))).div_const 2).const_mul _
  have he (ξ : Plane) : 𝓕 q ξ = (g (ξ-v)+g (ξ- -v))/2 := modulation f f.integrable N ξ
  have bound (ξ : Plane) : ‖weighted q ξ‖ * ‖weighted q ξ‖ ≤ B ξ := by
    have hh (w : Plane) (hw : ‖w‖ ≤ N) :
        h52Weight ξ ^ 2 * ‖g (ξ-w)‖^2 ≤ translationFactor*N^5 * M (ξ-w) := by
      unfold M
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (translated_weight hN hw ξ) (sq_nonneg _)
    rw [← sq,weighted_norm,mul_pow,he]
    refine (mul_le_mul_of_nonneg_left (Helmholtz.Critical.WFC0.midpoint _ _) (sq_nonneg _)).trans ?_
    unfold B
    rw [← mul_div_assoc,← mul_div_assoc,mul_add,mul_add]
    exact div_le_div_of_nonneg_right (add_le_add (hh _ hv) (hh _ (by rwa [norm_neg]))) (by norm_num)
  have hiq : Integrable q volume := by
    have hcont : Continuous (fun x : Plane => (Real.cos (N*x 1) : ℂ)) :=
      Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul
        (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ).continuous))
    exact ((Complex.continuous_ofReal.comp hc.continuous).mul hcont).integrable_of_hasCompactSupport h.mul_right
  have hl := weighted_mem hiq hb bound
  refine ⟨hl,?_⟩
  have hsq := weighted_gram hl hl hb bound
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)] at hsq
  refine hsq.trans_eq ?_
  unfold B
  rw [integral_const_mul,integral_div,integral_add (hi.comp_sub_right v) (hi.comp_sub_right (-v)),
    integral_sub_right_eq_self,integral_sub_right_eq_self]
  ring

theorem ripple_H52 {χ : Plane → ℝ} (hs : HasCompactSupport χ) (hc : ContDiff ℝ ∞ χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → ∃ u : HSpace,
      ⇑u =ᵐ[volume] weighted (Helmholtz.Critical.WFC0.ripple χ N) ∧
      ‖u‖ ≤ C*N^(5/2:ℝ) := by
  obtain ⟨D,hD,h⟩ := ripple_integral hs hc
  refine ⟨Real.sqrt D,Real.sqrt_nonneg _,fun N hN => ?_⟩
  obtain ⟨u,hu⟩ := h N hN
  refine ⟨u.toLp _,u.coeFn_toLp,?_⟩
  have hn := zero_le_one.trans hN
  have hs : (Real.sqrt D * N^(5/2:ℝ))^2 = D*N^5 := by
    rw [mul_pow,Real.sq_sqrt hD,← Real.rpow_mul_natCast hn,
      show (5/2:ℝ)*((2:ℕ):ℝ) = ((5:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  exact le_of_sq_le_sq (hu.trans_eq hs.symm) (by positivity)

#print axioms translated_weight
#print axioms ripple_integral
#print axioms ripple_H52
end Helmholtz.Instability.Strip
end
