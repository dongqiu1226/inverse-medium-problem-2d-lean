import Helmholtz.P1S6Slice

/-! Section 6. Duhamel bound for a translated guided-mode amplitude.
The first-order factor retains only the positive direction. -/
noncomputable section
open scoped ContDiff Real
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

def forward (l : ℝ) (f : ℝ → ℂ) (x : ℝ) := deriv f x + Complex.I * l * f x
def forced (l : ℝ) (f : ℝ → ℂ) (x : ℝ) := deriv (deriv f) x + (l:ℂ)^2 * f x
def defect (l : ℝ) (f : ℝ → ℂ) (x : ℝ) := f (x+π) - wave (-l) π * f x

variable {f : ℝ → ℂ}

theorem shift_deriv (hf : ContDiff ℝ ∞ f) (x t : ℝ) :
    HasDerivAt (fun s => f (x+s)) (deriv f (x+t)) t := by
  simpa only [one_smul, Function.comp_def] using!
    ((hf.differentiable (by simp) (x+t)).hasDerivAt.scomp t ((hasDerivAt_id' t).const_add x))

theorem driven_deriv (l : ℝ) (hf : ContDiff ℝ ∞ f) (x t : ℝ) :
    HasDerivAt (fun s => wave l s * forward l f (x+s)) (wave l t * forced l f (x+t)) t := by
  have hd : ContDiff ℝ ∞ (deriv f) := ContDiff.iterate_deriv 1 hf
  have hh := (wave_deriv l t).mul ((shift_deriv hd x t).add
    ((shift_deriv hf x t).const_mul (Complex.I * l)))
  convert hh using 1 <;> try rfl
  simp only [forced,Pi.add_apply]
  linear_combination wave l t * (l:ℂ)^2 * f (x+t) * Complex.I_sq

theorem defect_smooth (l : ℝ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (defect l f) :=
  (hf.comp (contDiff_id.add contDiff_const)).sub (contDiff_const.mul hf)

theorem forward_defect (l : ℝ) (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    forward l (defect l f) x = forward l f (x+π) - wave (-l) π * forward l f x := by
  have hs : HasDerivAt (fun t => f (t+π)) (deriv f (x+π)) x := by
    simpa only [one_smul, Function.comp_def] using!
      ((hf.differentiable (by simp) (x+π)).hasDerivAt.scomp x ((hasDerivAt_id' x).add_const π))
  have hd : HasDerivAt (defect l f) (deriv f (x+π) - wave (-l) π * deriv f x) x :=
    hs.sub ((hf.differentiable (by simp) x).hasDerivAt.const_mul _)
  rw [forward,hd.deriv,defect,forward,forward]
  ring

theorem duhamel (l : ℝ) (hf : ContDiff ℝ ∞ f) {x R : ℝ}
    (hs : ∀ t ∈ Icc (0:ℝ) π, ‖forced l f (x+t)‖ ≤ R) :
    ‖forward l (defect l f) x‖ ≤ R * π := by
  have hb := norm_image_sub_le_of_norm_deriv_le_segment' (a:=0) (b:=π) (C:=R)
    (f:=fun s => wave l s * forward l f (x+s)) (f':=fun s => wave l s * forced l f (x+s))
    (fun t _ => (driven_deriv l hf x t).hasDerivWithinAt)
    (fun t ht => by rw [norm_mul,wave_norm,one_mul]; exact hs t (Ico_subset_Icc_self ht))
    π (right_mem_Icc.mpr Real.pi_pos.le)
  have hw : wave l π * wave (-l) π = 1 := by
    unfold wave
    rw [← Complex.exp_add,Complex.ofReal_neg]
    convert Complex.exp_zero using 2
    ring
  rw [show wave l 0 = 1 by simp [wave],one_mul,add_zero,sub_zero] at hb
  rw [forward_defect l hf,← one_mul ‖_ - _‖,← wave_norm l π,← norm_mul,
    mul_sub,← mul_assoc,hw,one_mul]
  exact hb

#print axioms shift_deriv
#print axioms driven_deriv
#print axioms defect_smooth
#print axioms forward_defect
#print axioms duhamel
end Helmholtz.Instability.P1Strip
