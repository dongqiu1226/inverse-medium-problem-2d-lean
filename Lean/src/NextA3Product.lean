import NextA3Transpose
import HourAInverse

/-! A spatially varying frozen target is allowed. The compact signal
assumption needed for the parametrix is replaced by an L¹ condition on
the test and on the intermediate output. Both follow from finite spatial
support in the application. -/
noncomputable section
namespace Helmholtz.StaticConstruction.Kernels
open MeasureTheory Set Filter ContinuousLinearMap FourierTransform
open Helmholtz.Data (Plane)
open Helmholtz.Nontrapping (Signal)
open Helmholtz.Nontrapping.ShellGain
open Helmholtz.Nontrapping.LongChain (Op)
open Helmholtz.P1ShortJoin (compactSignals extend_bound)
open scoped ComplexConjugate InnerProduct SchwartzMap

variable {h C : ℝ} {D Q T : Op} {d a t : Plane → Plane → ℂ}
    {E : Envelope h C} {v : Signal}

def Frozen (d a t : Plane → Plane → ℂ) : Prop :=
  ∀ x, ∃ f g k : 𝓢(Plane,ℂ),
    (f : Plane → ℂ) = d x ∧ (g : Plane → ℂ) = a x ∧ (k : Plane → ℂ) = t x ∧
    ∀ ξ, 𝓕 f ξ * 𝓕 g ξ = 𝓕 k ξ

theorem swap (A : Profiles E) (hv : Integrable (v : Plane → ℂ)) (x : Plane) :
    (∫ u, ∫ y, A.factorKernel false x y u * v y) =
      ∫ y, (∫ u, A.factorKernel false x y u) * v y := by
  let H := fun p : Plane × Plane => A.factorKernel false x p.2 p.1 * v p.2
  have hm : StronglyMeasurable H :=
    (A.factor_cont false x).stronglyMeasurable.mul
      ((Lp.stronglyMeasurable v).comp_measurable measurable_snd)
  have hi : Integrable H ((volume : Measure Plane).prod (volume : Measure Plane)) := by
    refine ((E.finite.mul_const (E.J*C)).mul_prod hv.norm).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards with p
    unfold H
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (A.factor_bound _ _ _ _) (norm_nonneg _)
  simp_rw [← integral_mul_const]
  exact integral_integral_swap hi

theorem applied (A : Profiles E) (hw : ∀ x, A.w x = 1)
    (hd : Reads D A.d) (hq : Reads Q A.a) (hv : Integrable (v : Plane → ℂ))
    (hu : Integrable (Q v : Plane → ℂ)) :
    ∀ᵐ x ∂(volume : Measure Plane), D (Q v) x =
      ∫ y, (∫ u, A.factorKernel false x y u) * v y := by
  filter_upwards [hd (Q v) hu] with x hx
  rw [hx.2,← swap A hv x]
  have hp := (volume.measurePreserving_sub_left x).quasiMeasurePreserving
  rw [← integral_sub_left_eq_self (fun z => A.d x (x-z) * Q v z) volume x]
  apply integral_congr_ae
  filter_upwards [hp.tendsto_ae.eventually (hq v hv)] with u hu'
  have he : Q v (x-u) = ∫ y, A.a (x-u) (x-u-y)*v y := hu'.2
  rw [sub_sub_cancel,he,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [Profiles.factorKernel,Bool.false_eq_true,if_false,hw,mul_one,mul_assoc]

theorem exact_kernel (A : Profiles E) (hw : ∀ x, A.w x = 1)
    (hf : Frozen A.d A.a t) (x y : Plane) :
    (∫ u, A.factorKernel true x y u) = t x (x-y) := by
  obtain ⟨f,g,k,hf,hg,hk,he⟩ := hf x
  have h := frozen_product f g k (1:ℂ) 1
    (fun ξ => by rw [mul_one,one_mul,he]) (x-y)
  rw [one_mul,hk] at h
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards with u
  simp only [Profiles.factorKernel,if_true,hw,hf,hg,show x-y-u = x-u-y by abel]

theorem left_error (A : Profiles E) (hw : ∀ x, A.w x = 1)
    (hf : Frozen A.d A.a t) (hd : Reads D A.d) (hq : Reads Q A.a) (ht : Reads T t)
    (hv : Integrable (v : Plane → ℂ)) (hu : Integrable (Q v : Plane → ℂ)) :
    ∀ᵐ x ∂(volume : Measure Plane), (D (Q v)-T v) x =
      ∫ y, A.errorKernel x y * v y := by
  filter_upwards [applied A hw hd hq hv hu,ht v hv,Lp.coeFn_sub (D (Q v)) (T v)]
    with x hx hy hz
  have he (y : Plane) : A.errorKernel x y =
      (∫ u, A.factorKernel false x y u) - t x (x-y) := by
    rw [← exact_kernel A hw hf x y,← integral_sub (A.factor_integrable _ _ _)
      (A.factor_integrable _ _ _)]
    unfold Profiles.errorKernel
    apply integral_congr_ae
    filter_upwards with u
    simp only [Profiles.difference,Profiles.factorKernel,if_true,Bool.false_eq_true,if_false,mul_sub]
  have hi : Integrable (fun y => (∫ u, A.factorKernel false x y u) * v y) := by
    have hm : StronglyMeasurable (fun y => ∫ u, A.factorKernel false x y u) :=
      (A.factor_cont false x).stronglyMeasurable.integral_prod_left'
    refine (hv.norm.const_mul (∫ u, E.p u*(E.J*C))).mono'
      (hm.mul (Lp.stronglyMeasurable v)).aestronglyMeasurable ?_
    filter_upwards with y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_integral_le_of_norm_le
      (E.finite.mul_const _) (Eventually.of_forall (A.factor_bound false x y))) (norm_nonneg _)
  rw [hz,Pi.sub_apply,hx,hy.2,← integral_sub hi hy.1]
  apply integral_congr_ae
  filter_upwards with y
  rw [he,sub_mul]

theorem multiply (hh : 0 < h) (hc : 1 ≤ C) (h₁ : Controlled E d) (h₂ : Controlled E a)
    (hf : Frozen d a t) (hd : Reads D d) (hq : Reads Q a) (ht : Reads T t)
    (hu : ∀ f : Signal, Integrable (Q f : Plane → ℂ)) :
    ‖D*Q - T‖ ≤ 3*C^3*h := by
  have hc' : 0 < C := zero_lt_one.trans_le hc
  let A : Profiles E := ⟨d,a,fun _ => 1,h₁.cont,h₂.cont,continuous_const,h₁.bound,h₂.bound,
    fun _ => by simpa only [norm_one] using hc,h₂.vary,
    fun x y => by rw [sub_self,norm_zero]; positivity⟩
  obtain ⟨hi,hm⟩ := E.loss_mass hh hc'
  refine extend_bound _ (by positivity) ?_
  intro f hv
  exact difference_schur _ A.error_cont E.loss hi (A.error_bound hc') (by positivity)
    hm f _ (left_error A (fun _ => rfl) hf hd hq ht (compact_l1 hv) (hu f))

end Helmholtz.StaticConstruction.Kernels
end
