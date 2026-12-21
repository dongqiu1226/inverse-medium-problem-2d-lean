import Helmholtz.P1S6Regular

/-! Section 6. An explicit inverse of the ladder operator, with tail control. -/
noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

def primitive (f : ℝ → ℝ) (y : ℝ) := ∫ t in Iic y, f t
def back (q : ℝ) (f : ℝ → ℝ) (y : ℝ) :=
  -primitive (fun t => ground q t * f t) y / ground q y

variable {f : ℝ → ℝ} {q : ℝ}

theorem primitive_deriv (hf : Decays f) (y : ℝ) :
    HasDerivAt (primitive f) (f y) y := by
  have hc := hf.smooth.continuous
  have he : primitive f = fun z => (∫ t in (0:ℝ)..z, f t) + primitive f 0 := by
    funext z
    exact (sub_eq_iff_eq_add.mp (intervalIntegral.integral_Iic_sub_Iic
      hf.integrable.integrableOn hf.integrable.integrableOn))
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 y)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const _

theorem primitive_smooth (hf : Decays f) : ContDiff ℝ ∞ (primitive f) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun y => (primitive_deriv hf y).differentiableAt,?_⟩
  rw [show deriv (primitive f) = f from funext (fun y => (primitive_deriv hf y).deriv)]
  exact hf.smooth

theorem back_deriv (hq : 0 < q) (hf : Decays f) :
    deriv (back q f) = fun y => q * rho y * back q f y - f y := by
  have hg := (ground_regular hq).toDecays.mul hf
  funext y
  have hp := (ground_pos q y).ne'
  have hd := ((primitive_deriv hg y).neg.div (ground_derivative q y) hp).deriv
  unfold back
  refine hd.trans ?_
  simp only [Pi.neg_apply]
  field_simp
  ring

theorem raise_back (hq : 0 < q) (hf : Decays f) : raise q (back q f) = f := by
  funext y
  rw [raise, back_deriv hq hf]
  ring

theorem back_regular (hq : 0 < q) (hf : Decays f)
    (ho : (∫ y, ground q y * f y) = 0) : Regular (back q f) := by
  have hg := (ground_regular hq).toDecays.mul hf
  have hb : Decays (back q f) := by
    obtain ⟨r,hr,C,hC,hf'⟩ := hf.decay
    refine ⟨(primitive_smooth hg).neg.div (ground_smooth q)
      (fun y => (ground_pos _ _).ne'),r,hr,C/r,div_nonneg hC hr.le,fun y => ?_⟩
    rw [back,abs_div,abs_neg,abs_of_pos (ground_pos _ _),div_le_iff₀ (ground_pos _ _)]
    have haux : ∀ t : ℝ, |y| ≤ |t| →
        ‖ground q t * f t‖ ≤ ground q y * C * Real.exp (-r * |t|) := by
      intro t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ground_pos _ _),mul_assoc]
      exact mul_le_mul (ground_mono hq.le ht) (hf' t) (abs_nonneg _) (ground_pos q y).le
    rcases le_total y 0 with hy|hy
    · rw [primitive,← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le
        ((integrableOn_exp_mul_Iic hr y).const_mul (ground q y * C)) ?_).trans ?_
      swap
      · rw [integral_const_mul, integral_exp_mul_Iic hr,abs_of_nonpos hy,neg_mul_neg]
        exact le_of_eq (by ring)
      · filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
        have hty : t ≤ y := ht
        have ha := haux t (by rw [abs_of_nonpos hy,abs_of_nonpos (hty.trans hy)]; linarith)
        rwa [abs_of_nonpos (hty.trans hy), neg_mul_neg] at ha
    · have he := integral_add_compl (measurableSet_Iic (a:=y)) hg.integrable
      rw [compl_Iic, ho] at he
      rw [primitive,eq_neg_of_add_eq_zero_left he,abs_neg,← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) y).const_mul (ground q y * C)) ?_).trans ?_
      swap
      · rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hr),abs_of_nonneg hy]
        exact le_of_eq (by ring)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hty : y < t := ht
        have ha := haux t (by rw [abs_of_nonneg hy,abs_of_pos (hy.trans_lt hty)]; exact hty.le)
        rwa [abs_of_pos (hy.trans_lt hty)] at ha
  refine ⟨hb,?_⟩
  rw [back_deriv hq hf]
  exact (hb.drift q).sub hf

#print axioms primitive_deriv
#print axioms primitive_smooth
#print axioms back_deriv
#print axioms raise_back
#print axioms back_regular
end Helmholtz.Instability.P1Strip
