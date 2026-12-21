import GeArcCost

/-!
Lemma 5.6, lines 1842–1844. Classification C.
The two coefficients are real. Expanding the squared complex norm
eliminates the entire λ⁻¹ relative cross term.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

def rootPi := Real.sqrt (2*Real.pi)

variable {M a v κ s k : ℝ}

theorem rootPi_pos : 0 < rootPi := by unfold rootPi; positivity

theorem leading_width (hk : 0 < |κ|) :
    ‖leading κ‖ = rootPi * width |κ| := by
  have hh := Real.sqrt_pos_of_pos hk
  rw [leading_norm,Real.sqrt_div (by positivity),div_eq_iff hh.ne',rootPi]
  calc
    _ = Real.sqrt (2*Real.pi)*(Real.sqrt |κ| * width |κ|) := by rw [width_sqrt hk,mul_one]
    _ = _ := by ring

theorem phase_size (hk : 0 < |κ|) (hv : |v| ≤ M) :
    |v/(2*κ)| ≤ M * width |κ|^2 := by
  rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),width_inv hk,
    mul_one_div,div_le_div_iff₀ (by positivity) hk]
  nlinarith only [mul_le_mul_of_nonneg_right hv hk.le,mul_nonneg (abs_nonneg v) hk.le]

theorem approximation_norm (hk : 1 ≤ |κ|) (ha : |a| ≤ 2*M) (hv : |v| ≤ M) :
    ‖approximation κ a v‖ ≤ (3*rootPi*M)*width |κ| := by
  have hl := zero_lt_one.trans_le hk
  have hm := (abs_nonneg _).trans hv
  have hd := width_pos hl
  have ht := (powers_one hk).1.trans (powers_one hk).2
  have hh := (phase_size hl hv).trans (mul_le_of_le_one_right hm (pow_le_one₀ hd.le ht))
  rw [approximation,norm_mul,leading_width hl]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (mul_nonneg rootPi_pos.le hd.le)).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (add_le_add ha hh)
    (mul_nonneg rootPi_pos.le hd.le)).trans_eq (by ring)

theorem no_cross_term (hk : 0 < |κ|) (a v : ℝ) :
    ‖approximation κ a v‖^2 =
      (2*Real.pi/|κ|)*a^2 + (2*Real.pi/|κ|)*(v/(2*κ))^2 := by
  rw [approximation,norm_mul,mul_pow,leading_norm,Real.sq_sqrt (by positivity),
    Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.I_re,
    Complex.I_im,Complex.ofReal_im,Complex.add_im,Complex.mul_im]
  ring

theorem no_cross_error (hk : 1 ≤ |κ|) (hs : 0 < s) (hK : 1 ≤ k)
    (a : ℝ) (hv : |v| ≤ M) :
    |‖approximation κ a v‖^2 - (2*Real.pi/|κ|)*a^2| ≤
      (2*Real.pi*M^2)*budget |κ| s k := by
  have hl := zero_lt_one.trans_le hk
  have hm := (abs_nonneg _).trans hv
  have hh := (reduced_bounds hk hs hK).2.2.2.2
  rw [no_cross_term hl,add_sub_cancel_left,abs_of_nonneg (by positivity),budget_eq hl]
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (phase_size hl hv) 2
  rw [sq_abs,mul_pow,← pow_mul] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left hh (sq_nonneg M))
  exact (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2*Real.pi/|κ|)).trans_eq
    (by rw [width_inv hl]; ring)

#print axioms rootPi_pos
#print axioms leading_width
#print axioms phase_size
#print axioms approximation_norm
#print axioms no_cross_term
#print axioms no_cross_error
end Helmholtz.Simple.FiniteMorse.RealArc
end
