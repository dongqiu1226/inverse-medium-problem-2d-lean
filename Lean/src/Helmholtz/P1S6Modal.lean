import Helmholtz.P1S6Rows

/-! Section 6. Exact modal equation for the compactly cut off physical Helmholtz operator. -/
noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1Strip

def helm (q : ℝ) (w : ℝ × ℝ → ℂ) (z : ℝ × ℝ) :=
  dx (dx w) z - op q 0 (fun y => w (z.1,y)) z.2

variable {f g : ℝ → ℂ} {w : ℝ × ℝ → ℂ} {q : ℝ} {m : ℕ} {e : ℝ → ℝ}

theorem Test.moment_sub (hf : Test f) (hg : Test g) (he : Continuous e) :
    moment (fun y => f y - g y) e = moment f e - moment g e := by
  unfold moment
  simp_rw [sub_mul]
  exact integral_sub (hf.moment_integrable he) (hg.moment_integrable he)

theorem Test.moment_re (hf : Test f) (he : Continuous e) :
    (moment f e).re = pair (Complex.re ∘ f) e := by
  simpa [moment,pair,Complex.mul_re] using (integral_re (hf.moment_integrable he)).symm

theorem Test.moment_im (hf : Test f) (he : Continuous e) :
    (moment f e).im = pair (Complex.im ∘ f) e := by
  simpa [moment,pair,Complex.mul_im] using (integral_im (hf.moment_integrable he)).symm

theorem Test.moment_op (hf : Test f) (hm : (m:ℝ) < q) :
    moment (op q 0 f) (mode q m) = -((q-m:ℝ):ℂ)^2 * moment f (mode q m) := by
  have he : Continuous (mode q m) := (ladder_smooth _ _).continuous
  have hℓ (ℓ : ℂ →L[ℝ] ℝ) : ℓ ∘ op q 0 f = transverse q (ℓ ∘ f) := by
    rw [hf.op_comp]
    funext y
    simp [shifted]
  have hr : Complex.re ∘ op q 0 f = transverse q (Complex.re ∘ f) := hℓ Complex.reCLM
  have hi : Complex.im ∘ op q 0 f = transverse q (Complex.im ∘ f) := hℓ Complex.imCLM
  rw [← Complex.ofReal_pow,← Complex.ofReal_neg]
  apply Complex.ext
  · rw [(hf.pencil q 0).moment_re he,hr,(hf.re q).mode_pair hm,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero, hf.moment_re he]
  · rw [(hf.pencil q 0).moment_im he,hi,(hf.im q).mode_pair hm,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero, hf.moment_im he]

theorem Patch.modal_helm (hw : Patch w) (hm : (m:ℝ) < q) :
    modal (mode q m) (helm q w) = forced (q-m) (modal (mode q m) w) := by
  have he : ContDiff ℝ ∞ (mode q m) := ladder_smooth _ _
  funext x
  rw [forced,hw.modal_deriv he,hw.px.modal_deriv he]
  unfold modal helm
  rw [(hw.px.px.lineY x).moment_sub ((hw.lineY x).pencil q 0) he.continuous,
    (hw.lineY x).moment_op hm]
  ring

theorem Patch.helm_eq (hw : Patch w) (q : ℝ) :
    helm q w = fun z => dx (dx w) z + dy (dy w) z +
      ((q*(q+1)*index z.2:ℝ):ℂ) * w z := by
  funext z
  rw [helm,op,hw.derivY,hw.py.derivY]
  push_cast
  ring

theorem Patch.helm_test (hw : Patch w) (q : ℝ) : Patch (helm q w) := by
  have hs : ContDiff ℝ ∞ index := by
    unfold index
    exact contDiff_const.div (Real.contDiff_cosh.pow 2)
      (fun y => pow_ne_zero _ (Real.cosh_pos _).ne')
  have hv : ContDiff ℝ ∞ (fun z : ℝ × ℝ => ((q*(q+1)*index z.2:ℝ):ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (hs.comp contDiff_snd))
  rw [hw.helm_eq]
  exact ⟨(hw.px.px.smooth.add hw.py.py.smooth).add (hv.mul hw.smooth),
    (hw.px.px.compact.add hw.py.py.compact).add hw.compact.mul_left⟩

#print axioms Test.moment_sub
#print axioms Test.moment_re
#print axioms Test.moment_im
#print axioms Test.moment_op
#print axioms Patch.modal_helm
#print axioms Patch.helm_eq
#print axioms Patch.helm_test
end Helmholtz.Instability.P1Strip
