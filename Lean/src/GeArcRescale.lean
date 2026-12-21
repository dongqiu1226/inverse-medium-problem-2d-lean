import GeArcTransformed

/-!
Lemma 5.6, lines 1744–1757. Classification C.
Only kρ ≥ 1 is needed. Using Rk with R bounding ρ absorbs the range
1/R ≤ k < 1 without changing the physical integral.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

variable {b M E R r k s κ : ℝ}

def magnify (R : ℝ) (f : ℝ → ℂ) := fun t ↦ (R:ℂ)*f t

theorem FirstC.magnify_both {f g : ℝ → ℂ} (hf : FirstC f g b) (R : ℝ) :
    FirstC (magnify R f) (magnify R g) b :=
  ⟨fun x hx ↦ (hf.1 x hx).const_mul _,continuousOn_const.mul hf.2⟩

theorem magnify_norm (hr : 0 < R) {w : ℂ} (hw : ‖w‖ ≤ M) :
    ‖(R:ℂ)*w‖ ≤ R*M := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  exact mul_le_mul_of_nonneg_left hw hr.le

theorem measured_rescale (hr : 0 < R) (κ k : ℝ) (p : Amp b) (f : ℝ → ℂ) (u e : ℂ) :
    measured κ (R*k) p (magnify R f) u e = measured κ k p f u e := by
  have he : complexWave κ b (magnify R f) = (R:ℂ)*complexWave κ b f := by
    have hh (x : ℝ) : quad κ x * magnify R f x = (R:ℂ)*(quad κ x * f x) := by
      unfold magnify
      ring
    unfold complexWave
    simp only [hh,intervalIntegral.integral_const_mul]
  have hr' : (R:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [measured,he,Complex.ofReal_mul,mul_div_mul_left _ _ hr']
  rfl

theorem error_rescale (hr : 1 ≤ R) (hk : 0 < k) (hl : 0 < |κ|) (he : 0 ≤ E) :
    E*(1/|κ|^2 + 1/(k*|κ|)) ≤ (R*E)*(1/|κ|^2 + 1/(R*k*|κ|)) := by
  have hr' := zero_lt_one.trans_le hr
  rw [mul_add,mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left he hr) (by positivity)) (le_of_eq ?_)
  field_simp

theorem budget_rescale (hr : 1 ≤ R) (hk : 0 < k) (hl : 0 < |κ|) (s : ℝ) :
    budget |κ| s (R*k) ≤ budget |κ| s k :=
  add_le_add le_rfl (one_div_le_one_div_of_le (mul_pos hk hl)
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hk.le hr) hl.le))

#print axioms FirstC.magnify_both
#print axioms magnify_norm
#print axioms measured_rescale
#print axioms error_rescale
#print axioms budget_rescale
end Helmholtz.Simple.FiniteMorse.RealArc
end
