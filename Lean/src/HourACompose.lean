import HourASchur

/-!
Composition on compactly supported tests. At each x freeze both the
short kernel profile and w. The frozen identity in frequency variables
is proved by Schwartz convolution. Integrability of the kernel
composition is supplied by the two envelope bounds and the compact
physical support of the test.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain
open MeasureTheory Filter LongChain FourierTransform
open EscapeGraph (integralRep)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (cutoff_l1)
open scoped SchwartzMap

theorem realTest.integrable {v : Signal} (hv : realTest v) : Integrable (v : Plane → ℂ) := by
  apply cutoff_l1 (isCompact_closedBall (0:Plane) (5/4)) v
  filter_upwards [hv.2.2] with x hx
  intro h
  simp only [Metric.mem_closedBall,dist_zero_right,not_le] at h
  exact hx h.le

/-- The scaled symbols include the 2π change to cycles. This identity is
only pointwise symbol multiplication, without an operator remainder. -/
theorem frozen_product (d a t : 𝓢(Plane,ℂ)) (w θ : ℂ)
    (eqn : ∀ ξ, 𝓕 d ξ * 𝓕 a ξ * w = θ * 𝓕 t ξ) (v : Plane) :
    (∫ u, d u * (a (v-u) * w)) = θ*t v := by
  let f := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) d a
  have he : 𝓕 (w • f) = 𝓕 (θ • t) := by
    unfold f
    rw [FourierTransform.fourier_smul,FourierTransform.fourier_smul,
        SchwartzMap.fourier_convolution]
    ext ξ : 1
    change w * (𝓕 d ξ * 𝓕 a ξ) = θ * 𝓕 t ξ
    rw [mul_comm w,eqn]
  have hg : w • f = θ • t := by
    simpa only [fourierInv_fourier_eq] using congrArg (fun p : 𝓢(Plane,ℂ) => 𝓕⁻ p) he
  have hz := congrArg (fun p : 𝓢(Plane,ℂ) => p v) hg
  change w * f v = θ * t v at hz
  unfold f at hz
  rw [SchwartzMap.convolution_apply,MeasureTheory.convolution,← integral_const_mul] at hz
  refine Eq.trans ?_ hz
  apply integral_congr_ae
  filter_upwards with u
  change d u * (a (v-u)*w) = w * (d u * a (v-u))
  ring

namespace Profiles
variable {h C : ℝ} {E : Envelope h C} (A : Profiles E)

/-- The Boolean switch changes only the two position arguments. The
momentum differences are exactly the same in both products. -/
def factorKernel (freeze : Bool) (x y u : Plane) :=
  A.d x u * (A.a (if freeze then x else x-u) (x-u-y) * A.w (if freeze then x else y))

theorem factor_cont (b : Bool) (x : Plane) :
    Continuous (fun p : Plane × Plane => A.factorKernel b x p.2 p.1) := by
  have hd : Continuous (fun u => A.d x u) := A.dc.comp (continuous_const.prodMk continuous_id)
  cases b
  · exact (hd.comp continuous_fst).mul
      ((A.ac.comp (by fun_prop : Continuous (fun p : Plane × Plane => (x-p.1,x-p.1-p.2)))).mul
        (A.wc.comp continuous_snd))
  · exact (hd.comp continuous_fst).mul
      ((A.ac.comp (by fun_prop : Continuous (fun p : Plane × Plane => (x,x-p.1-p.2)))).mul
        (continuous_const (y := A.w x)))

theorem factor_bound (b : Bool) (x y u : Plane) :
    ‖A.factorKernel b x y u‖ ≤ E.p u * (E.J*C) := by
  unfold factorKernel
  rw [norm_mul,norm_mul]
  exact mul_le_mul (A.db _ _) (mul_le_mul ((A.ab _ _).trans (E.ceiling _)) (A.wb _)
    (norm_nonneg _) E.jpos) (by positivity) (E.pos _)

theorem factor_integrable (b : Bool) (x y : Plane) :
    Integrable (A.factorKernel b x y) := by
  have hc : Continuous (A.factorKernel b x y) :=
    (A.factor_cont b x).comp (continuous_id.prodMk continuous_const)
  exact (E.finite.mul_const (E.J*C)).mono' hc.aestronglyMeasurable
    (Eventually.of_forall (A.factor_bound b x y))

theorem factor_swap (b : Bool) {v : Signal} (hv : realTest v) (x : Plane) :
    (∫ u, ∫ y, A.factorKernel b x y u * v y) =
      ∫ y, (∫ u, A.factorKernel b x y u) * v y := by
  let H := fun p : Plane × Plane => A.factorKernel b x p.2 p.1 * v p.2
  have hm : StronglyMeasurable H :=
    (A.factor_cont b x).stronglyMeasurable.mul
      ((Lp.stronglyMeasurable v).comp_measurable measurable_snd)
  have hi : Integrable H ((volume : Measure Plane).prod (volume : Measure Plane)) := by
    refine ((E.finite.mul_const (E.J*C)).mul_prod hv.integrable.norm).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards with p
    unfold H
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (A.factor_bound _ _ _ _) (norm_nonneg _)
  simp_rw [← integral_mul_const]
  exact integral_integral_swap hi

variable {D Q W T V : Op} {t : Plane → ℂ} {θ : Plane → ℂ}

/-- Actual composition, with no frozen coefficients. -/
theorem applied (hd : integralRep D (fun x y => A.d x (x-y)))
    (hq : integralRep Q (fun x y => A.a x (x-y))) (hw : ActsBy W A.w)
    {v : Signal} (hv : realTest v) :
    ∀ᵐ x ∂(volume : Measure Plane), D (Q (W v)) x =
      ∫ y, (∫ u, A.factorKernel false x y u) * v y := by
  filter_upwards [hd (Q (W v))] with x hx
  rw [hx.2,← A.factor_swap false hv x]
  have hp := (volume.measurePreserving_sub_left x).quasiMeasurePreserving
  rw [← integral_sub_left_eq_self (fun z => A.d x (x-z) * Q (W v) z) volume x]
  apply integral_congr_ae
  filter_upwards [hp.tendsto_ae.eventually (hq (W v))] with u hu
  change Integrable (fun y => A.a (x-u) (x-u-y) * W v y) ∧
    Q (W v) (x-u) = ∫ y, A.a (x-u) (x-u-y)*W v y at hu
  rw [sub_sub_cancel,hu.2,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hw v] with y hy
  simp only [hy,factorKernel,Bool.false_eq_true,if_false]
  ring

def SymbolInverse (t : Plane → ℂ) (θ : Plane → ℂ) : Prop :=
  ∀ x, ∃ d a b : 𝓢(Plane,ℂ),
    (d : Plane → ℂ) = A.d x ∧ (a : Plane → ℂ) = A.a x ∧ (b : Plane → ℂ) = t ∧
    ∀ ξ, 𝓕 d ξ * 𝓕 a ξ * A.w x = θ x * 𝓕 b ξ

theorem frozen_kernel (hinv : A.SymbolInverse t θ) (x y : Plane) :
    (∫ u, A.factorKernel true x y u) = θ x * t (x-y) := by
  obtain ⟨d,a,b,hd,ha,hb,he⟩ := hinv x
  rw [← hb,← frozen_product d a b (A.w x) (θ x) he]
  apply integral_congr_ae
  filter_upwards with u
  change A.d x u * (A.a x (x-u-y) * A.w x) = (d : Plane → ℂ) u *
    ((a : Plane → ℂ) (x-y-u) * A.w x)
  rw [hd,ha,show x-y-u = x-u-y by abel]

theorem error_rep (hd : integralRep D (fun x y => A.d x (x-y)))
    (hq : integralRep Q (fun x y => A.a x (x-y))) (hw : ActsBy W A.w)
    (ht : integralRep T (fun x y => t (x-y))) (hθ : ActsBy V θ)
    (hinv : A.SymbolInverse t θ) {v : Signal} (hv : realTest v) :
    ∀ᵐ x ∂(volume : Measure Plane), (D (Q (W v))-V (T v)) x =
      ∫ y, A.errorKernel x y * v y := by
  filter_upwards [A.applied hd hq hw hv,ht v,hθ (T v),
    Lp.coeFn_sub (D (Q (W v))) (V (T v))] with x hx hy hz hs
  have he (y : Plane) : A.errorKernel x y =
      (∫ u, A.factorKernel false x y u) - θ x * t (x-y) := by
    rw [← A.frozen_kernel hinv x y,← integral_sub (A.factor_integrable _ _ _)
      (A.factor_integrable _ _ _)]
    unfold errorKernel
    apply integral_congr_ae
    filter_upwards with u
    simp only [difference,factorKernel,if_true,Bool.false_eq_true,if_false,mul_sub]
  have hi : Integrable (fun y => (∫ u, A.factorKernel false x y u) * v y) := by
    have hm : StronglyMeasurable (fun y => ∫ u, A.factorKernel false x y u) :=
      (A.factor_cont false x).stronglyMeasurable.integral_prod_left'
    refine (hv.integrable.norm.const_mul (∫ u, E.p u*(E.J*C))).mono'
      (hm.mul (Lp.stronglyMeasurable v)).aestronglyMeasurable ?_
    filter_upwards with y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_integral_le_of_norm_le
      (E.finite.mul_const _) (Eventually.of_forall (A.factor_bound false x y))) (norm_nonneg _)
  rw [hs,Pi.sub_apply,hx,hz,hy.2,← integral_const_mul,← integral_sub hi (hy.1.const_mul _)]
  apply integral_congr_ae
  filter_upwards with y
  rw [he,sub_mul,mul_assoc]

/-- The first-order composition bound in the manuscript follows from
a pointwise symbol identity and the rapid, Lipschitz profiles. -/
theorem composition (hc : 0 < C) (hh : 0 < h)
    (hd : integralRep D (fun x y => A.d x (x-y)))
    (hq : integralRep Q (fun x y => A.a x (x-y))) (hw : ActsBy W A.w)
    (ht : integralRep T (fun x y => t (x-y))) (hθ : ActsBy V θ)
    (hinv : A.SymbolInverse t θ) {v : Signal} (hv : realTest v) :
    ‖D (Q (W v)) - V (T v)‖ ≤ 3*C^3*h*‖v‖ := by
  obtain ⟨hi,hm⟩ := E.loss_mass hh hc
  exact difference_schur _ A.error_cont E.loss hi (A.error_bound hc) (by positivity)
    hm v _ (A.error_rep hd hq hw ht hθ hinv hv)

end Profiles
end Helmholtz.Nontrapping.ShellGain
end
