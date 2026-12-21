import GeArcOrderOne

/-!
Lemma 5.6, line 1793. Classification C.
Pass from the real one-derivative estimate to the complex B term.
Its real and imaginary parts have the same support and bound.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

def complexWave (κ b : ℝ) (f : ℝ → ℂ) := ∫ x in (-b)..b, quad κ x * f x

variable {b M d κ : ℝ}

theorem first_both {f g : Scalar} (hd : 0 < d) (hb : 0 ≤ b) (hm : 0 ≤ M)
    (hf : First f g (-b) b)
    (hc : ∀ x ∈ sym b, |f x| ≤ M ∧ |g x| ≤ M) (hk : |κ| * d^2 = 1) :
    ‖osc κ (-b) b f‖ ≤ 2*(b+4)*M*d := by
  have hh : First (flip f) (negFlip g) 0 b := by
    refine ⟨?_,(hf.2.comp continuous_neg.continuousOn (fun _ hx ↦ part_left hx)).neg⟩
    intro x hx
    have hu := (hf.1 _ (part_left hx)).comp x (hasDerivAt_id' x).neg
    simpa [flip,negFlip,Function.comp_def] using! hu
  have hl := first_right hd hb hm hh (fun x hx ↦ by
    simpa only [flip,negFlip,abs_neg] using hc (-x) (part_left hx)) hk
  have hr := first_right hd hb hm (hf.mono (part_right hb))
    (fun x hx ↦ hc x (part_right hb hx)) hk
  rw [oscillation_split hb hf.cont]
  exact (norm_add_le _ _).trans ((add_le_add hl hr).trans_eq (by ring))

def FirstC (f g : ℝ → ℂ) (b : ℝ) :=
  (∀ x ∈ sym b, HasDerivAt f (g x) x) ∧ ContinuousOn g (sym b)

theorem complex_first {f g : ℝ → ℂ} (hd : 0 < d) (hb : 0 ≤ b) (hm : 0 ≤ M)
    (hf : FirstC f g b)
    (hc : ∀ x ∈ sym b, ‖f x‖ ≤ M ∧ ‖g x‖ ≤ M) (hk : |κ| * d^2 = 1) :
    ‖complexWave κ b f‖ ≤ 4*(b+4)*M*d := by
  let r := fun x ↦ (f x).re
  let i := fun x ↦ (f x).im
  have hr : First r (fun x ↦ (g x).re) (-b) b :=
    ⟨fun x hx ↦ Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hf.1 x hx),
      Complex.continuous_re.comp_continuousOn hf.2⟩
  have hi : First i (fun x ↦ (g x).im) (-b) b :=
    ⟨fun x hx ↦ Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hf.1 x hx),
      Complex.continuous_im.comp_continuousOn hf.2⟩
  have h₁ := first_both hd hb hm hr (fun x hx ↦
    ⟨(Complex.abs_re_le_norm _).trans (hc x hx).1,
      (Complex.abs_re_le_norm _).trans (hc x hx).2⟩) hk
  have h₂ := first_both hd hb hm hi (fun x hx ↦
    ⟨(Complex.abs_im_le_norm _).trans (hc x hx).1,
      (Complex.abs_im_le_norm _).trans (hc x hx).2⟩) hk
  have hu : -b ≤ b := by linarith
  have he : complexWave κ b f =
      osc κ (-b) b r + osc κ (-b) b i * Complex.I := by
    have hx (x : ℝ) :
        quad κ x * f x = quad κ x * (r x:ℂ) + quad κ x * (i x:ℂ) * Complex.I := by
      rw [mul_assoc,← mul_add]
      exact congrArg (quad κ x * ·) (Complex.re_add_im _).symm
    unfold complexWave osc
    simp only [hx]
    rw [intervalIntegral.integral_add (arc_mem hu κ hr.cont)
      ((arc_mem hu κ hi.cont).mul_const _),intervalIntegral.integral_mul_const]
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

#print axioms first_both
#print axioms complex_first
end Helmholtz.Simple.FiniteMorse.RealArc
end
