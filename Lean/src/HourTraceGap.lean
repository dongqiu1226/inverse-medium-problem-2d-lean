import HourTerminalWindow

/- Lemma 4.5. Test the physical spectral jump on an arbitrary
localized complement. It is enough to localize one side of Uχ.
The opposite side is handled by taking the imaginary part. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Real InnerProduct ComplexConjugate Topology ContDiff
open Helmholtz.Direct.Cut (Synthesis)
open Helmholtz.Paper.SmoothRows (gram)
open Helmholtz.Radial.Circle (CircleL2)
variable {U : ℝ → Op} {Q : Op} {«ω» χ : ℝ → ℝ} {h T E S A M F K b a C : ℝ}
    {m : ℝ → Plane → ℝ} {x : Signal}

def smallPair (m : ℝ → Plane → ℝ) (χ : ℝ → ℝ) (h T : ℝ) (x : Signal) (C : ℝ) :=
  ∀ t ∈ Icc 0 T, ‖inner ℂ x (P1S4Resolvent.operator m χ h t x)‖ ≤ C

theorem small_half (hh : 0 < h) (ht : 0 ≤ T)
    (hc : Continuous (fun t => U t (Q x)))
    (hu : ∀ t, (U t).comp Q = P1S4Resolvent.operator m χ h t)
    (hw : Continuous «ω») (hω : ∀ t ∈ Icc 0 T, |«ω» t| ≤ M)
    (hs : smallPair m χ h T x C) :
    ‖inner ℂ x (halfResolvent U h E T «ω» (Q x))‖ ≤ M/h*C*T := by
  have hi : Continuous (cutDrive U h E «ω» (Q x)) := by
    rw [show cutDrive U h E «ω» (Q x) = _ from funext (cut_identity U h E «ω» (Q x))]
    exact (show Continuous (fun t => Complex.I/(h:ℂ)*oscillation h «ω» E t) by
      unfold oscillation; fun_prop).smul hc
  have h₀ := (abs_nonneg _).trans (hω 0 ⟨le_rfl,ht⟩)
  rw [halfResolvent,intervalIntegral.integral_of_le ht,
    ← integral_inner (hi.intervalIntegrable (μ := volume) 0 T).1,
    ← intervalIntegral.integral_of_le ht]
  have hb (t : ℝ) (htm : t ∈ uIoc 0 T) :
      ‖inner ℂ x (cutDrive U h E «ω» (Q x) t)‖ ≤ M/h*C := by
    rw [uIoc_of_le ht] at htm
    have ht' := Ioc_subset_Icc_self htm
    rw [cut_identity,inner_smul_right,norm_mul,norm_mul,norm_div,Complex.norm_I,
      Complex.norm_real,Real.norm_of_nonneg hh.le,oscillation,norm_mul,
      Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
    · rw [one_div,← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right (hω t ht') hh.le
    · simpa only [← hu,comp_apply] using hs t ht'
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans_eq
    (by rw [sub_zero,abs_of_nonneg ht])

theorem trace_square (hh : 0 < h) (r : CircleL2) :
    ‖r‖^2 = (8*π^2*h^2)*‖densityPair h r r‖ := by
  have hd : gram r r = ((4*π*h^2:ℝ):ℂ)*densityPair h r r := by
    unfold densityPair
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (by positivity : (4*π*h^2:ℝ) ≠ 0))]
  have he := congrArg norm (Paper.SmoothRows.gram_diag hd)
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (by positivity : 0 ≤ 8*π^2*h^2)] at he
  exact he

theorem diagonal_residual (hh : 0 < h) (r : CircleL2) (J : Signal → Signal)
    (he : χ E = 1)
    (hjump : ‖(χ E:ℂ)*densityPair h r r - jumpFactor * bracket J x x‖ ≤ A)
    (hhalf : ‖inner ℂ x (J x)‖ ≤ C) :
    ‖r‖^2 ≤ (8*π^2*h^2)*(A+2*C) := by
  rw [he,Complex.ofReal_one,one_mul] at hjump
  rw [trace_square hh]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_le_norm_sub_add _ (jumpFactor * bracket J x x)).trans
    (add_le_add hjump ?_)
  rw [norm_mul,bracket,two_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) jump_bound).trans
    ((norm_sub_le _ _).trans (add_le_add hhalf (by rwa [Complex.norm_conj])))

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
end
