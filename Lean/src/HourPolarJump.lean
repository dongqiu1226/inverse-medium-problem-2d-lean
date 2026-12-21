import HourWindowTail
import HourDCuts
import Helmholtz.P1S4DTruncate

/- From the diagonal identity of Lemma 2.2 to the polarized Stone
density of Lemma 4.3. The zeroth order correction to each outgoing
half is real self-adjoint and cancels only after subtraction. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Real Topology ContDiff InnerProduct ComplexConjugate
open Helmholtz.Direct.Cut (Jump Resolvent Synthesis)
open Helmholtz.Radial.Circle (CircleL2)
open Helmholtz.Paper.SmoothRows (gram)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.P1S4Actual (physical)

theorem polarized_zero {A : Op} (hz : ∀ z, inner ℂ z (A z) = 0) (x y : Signal) :
    inner ℂ x (A y) = 0 := by
  have hp := hz (x+y)
  have hi := hz (x + Complex.I • y)
  simp only [map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    Complex.conj_I,hz,mul_zero,add_zero,zero_add] at hp hi
  have h : Complex.I * (inner ℂ x (A y) - inner ℂ y (A x)) = 0 := by
    linear_combination hi
  have he := (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero
  linear_combination (hp + he)/2

variable {V : Synthesis} {R : Resolvent} {h : ℝ}

theorem mixed_jump (hj : Jump R V) (x y : Signal) :
    inner ℂ x (R y) - conj (inner ℂ y (R x)) =
      ((π:ℂ)*Complex.I) * inner ℂ (adjoint V x) (adjoint V y) := by
  let A : Op := R - adjoint R - ((π:ℂ)*Complex.I) • (V.comp (adjoint V))
  have he (u v : Signal) : inner ℂ u (A v) =
      inner ℂ u (R v) - conj (inner ℂ v (R u)) -
        ((π:ℂ)*Complex.I) * inner ℂ (adjoint V u) (adjoint V v) := by
    simp only [A,sub_apply,smul_apply,comp_apply,inner_sub_right,inner_smul_right,
      inner_conj_symm]
    rw [adjoint_inner_right,adjoint_inner_left V]
  have hz (z : Signal) : inner ℂ z (A z) = 0 := by
    obtain ⟨b,hb,h⟩ := hj z
    have hq : adjoint V z = b := by
      apply ext_inner_right ℂ
      intro g
      rw [adjoint_inner_left,hb]
    rw [he,hq,inner_self_eq_norm_sq_to_K]
    change inner ℂ z (R z) - conj (inner ℂ z (R z)) - _ * (↑‖b‖ : ℂ)^2 = 0
    rw [← Complex.ofReal_pow]
    apply Complex.ext <;> simp only [Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.zero_re,Complex.zero_im] <;> linarith
  exact sub_eq_zero.mp ((he x y).symm.trans (polarized_zero hz x y))

def traceRow (V : Synthesis) (x : Signal) : CircleL2 :=
  ((2*π:ℝ):ℂ) • adjoint V x

theorem normalized_mixed (hj : Jump R V) (hh : 0 < h) (x y : Signal) :
    densityPair h (traceRow V x) (traceRow V y) =
      jumpFactor * (((h:ℂ)^2)⁻¹ * (inner ℂ x (R y) - conj (inner ℂ y (R x)))) := by
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hn := Complex.ofReal_ne_zero.mpr hh.ne'
  rw [mixed_jump hj,densityPair,gram,traceRow,traceRow,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,jumpFactor]
  push_cast
  field_simp [Complex.I_ne_zero]
  <;> ring

theorem reverse_kernel (m : ℝ → Plane → ℝ) (χ : ℝ → ℝ) (b d : Symbol) (h t : ℝ)
    (x y : Plane) :
    conj (fieldKernel m d b χ h (-t) y x) = fieldKernel m b d χ h t x y := by
  simp only [fieldKernel,P1S4Actual.physical,P1S4Embed.kernel,inner_conj_symm,← adjoint_inner_right,
    P1S4Resolvent.operator,Helmholtz.P1S4Local.wave_adjoint]

theorem reverse_time {«ω» : ℝ → ℝ} (he : ∀ t, «ω» (-t) = «ω» t)
    (m : ℝ → Plane → ℝ) (χ : ℝ → ℝ) (b d : Symbol) (h E : ℝ) (x y : Plane) :
    lowerTime h «ω» (fieldKernel m b d χ h) E x y =
      conj (upperTime h «ω» (fieldKernel m d b χ h) E y x) := by
  rw [lowerTime,upperTime,map_mul,map_div₀,Complex.conj_I,Complex.conj_ofReal,
    neg_div,← integral_conj]
  congr 1
  rw [← integral_indicator measurableSet_Iic,← integral_indicator measurableSet_Ioi]
  conv_rhs => rw [← integral_neg_eq_self _ volume]
  apply integral_congr_ae
  have hn : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := by rw [ae_iff];simp
  filter_upwards [hn] with t ht
  rcases ht.lt_or_gt with h'|h'
  · rw [indicator_of_mem (show t ∈ Iic (0:ℝ) from h'.le),
      indicator_of_mem (show -t ∈ Ioi (0:ℝ) from neg_pos.mpr h')]
    simp only [timeIntegrand,map_mul,reverse_kernel,he,← Complex.exp_conj,Complex.conj_ofReal,
      Complex.conj_I,neg_mul,neg_div,Complex.ofReal_neg,neg_mul_neg,map_neg,mul_neg,neg_neg]
  rw [indicator_of_notMem (show t ∉ Iic (0:ℝ) from not_le.mpr h'),
    indicator_of_notMem (show -t ∉ Ioi (0:ℝ) from not_lt.mpr (neg_nonpos.mpr h'.le))]

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
end
