import ScKernels
import AngularRows

/-!
Lemma 4.6, lines 1072–1083. Construct the operator from
square-integrable Hilbert-valued rows. In the physical application
the row contains the two conjugated angular factors and χ(E).
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open ContinuousLinearMap


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def kernelAction (A : Op) (K : Plane → Plane → ℂ) : Prop :=
  ∀ f : Signal, ∀ᵐ x ∂(volume : Measure Plane),
    Integrable (fun y ↦ K x y * f y) ∧ A f x = ∫ y, K x y * f y

def boundedRow (K : Plane → H) : Prop :=
  AEStronglyMeasurable K volume ∧ Integrable (fun x ↦ ‖K x‖^2)

theorem row_vector_exists {K : Plane → H} (hk : boundedRow K) (v : H) :
    ∃ u : Signal, (∀ᵐ x ∂(volume : Measure Plane), u x = inner ℂ (K x) v) ∧
      ‖u‖ ≤ Real.sqrt (∫ x, ‖K x‖^2) * ‖v‖ := by
  let f := fun x ↦ inner ℂ (K x) v
  have hf : AEStronglyMeasurable f volume :=
    hk.1.inner aestronglyMeasurable_const
  have hl (x : Plane) : ‖f x‖^2 ≤ ‖K x‖^2 * ‖v‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
  have hu := hk.2.mul_const (‖v‖^2)
  have hi : Integrable (fun x ↦ ‖f x‖^2) := by
    apply hu.mono' (hf.norm.pow 2)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hl x
  have hp := (memLp_two_iff_integrable_sq_norm hf).mpr hi
  let u : Signal := hp.toLp f
  have he : (u : Plane → ℂ) =ᵐ[volume] f := hp.coeFn_toLp
  refine ⟨u,he,?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [signal_energy,mul_pow,Real.sq_sqrt (integral_nonneg (fun _ ↦ sq_nonneg _)),
    ← integral_mul_const]
  apply integral_mono_ae (Lp.memLp u).norm.integrable_sq hu
  filter_upwards [he] with x hx
  rw [hx]
  exact hl x

theorem row_operator_exists {K : Plane → H} (hk : boundedRow K) :
    ∃ V : H →L[ℂ] Signal, Represents V K := by
  choose T ht hb using row_vector_exists hk
  let L : H →ₗ[ℂ] Signal := {
    toFun := T
    map_add' := by
      intro v w
      apply Lp.ext
      filter_upwards [ht (v+w),ht v,ht w,Lp.coeFn_add (T v) (T w)] with x h0 h1 h2 h3
      rw [h0,h3,Pi.add_apply,h1,h2,inner_add_right]
    map_smul' := by
      intro c v
      simp only [RingHom.id_apply]
      apply Lp.ext
      filter_upwards [ht (c • v),ht v,Lp.coeFn_smul c (T v)] with x h0 h1 h2
      rw [h0,h2,Pi.smul_apply,h1,inner_smul_right,smul_eq_mul] }
  exact ⟨L.mkContinuous _ hb,ht⟩

theorem measured_row {K : Plane → H} {V : H →L[ℂ] Signal} (hv : Represents V K)
    (f : Signal) (u : H) :
    Integrable (fun x ↦ inner ℂ u (K x) * f x) ∧
    inner ℂ u (adjoint V f) = ∫ x, inner ℂ u (K x) * f x := by
  have he : (fun x ↦ inner ℂ (V u x) (f x)) =ᵐ[volume] fun x ↦ inner ℂ u (K x) * f x := by
    filter_upwards [hv u] with x hx
    change f x * conj (V u x) = _
    rw [hx,inner_conj_symm,mul_comm]
  refine ⟨(L2.integrable_inner (𝕜 := ℂ) _ _).congr he,?_⟩
  rw [adjoint_inner_right,L2.inner_def]
  exact integral_congr_ae he

theorem physical_gram {K L : Plane → H} {V W : H →L[ℂ] Signal}
    (hv : Represents V K) (hw : Represents W L) :
    kernelAction (V.comp (adjoint W)) (fun x y ↦ inner ℂ (K x) (L y)) := by
  intro f
  filter_upwards [hv (adjoint W f)] with x hx
  obtain ⟨hi,he⟩ := measured_row hw f (K x)
  exact ⟨hi,hx.trans he⟩


theorem kernel_unique {K : Plane → Plane → ℂ} {A B : Op}
    (ha : kernelAction A K) (hb : kernelAction B K) : A = B := by
  ext f : 1
  apply Lp.ext
  filter_upwards [ha f,hb f] with x hx hy
  exact hx.2.trans hy.2.symm

theorem scale_kernel {K : Plane → Plane → ℂ} {A : Op}
    (ha : kernelAction A K) (c : ℂ) :
    kernelAction (c • A) (fun x y ↦ c * K x y) := by
  intro f
  filter_upwards [ha f,Lp.coeFn_smul c (A f)] with x hx hc
  obtain ⟨hi,he⟩ := hx
  simp only [mul_assoc]
  refine ⟨hi.const_mul c,?_⟩
  rw [ContinuousLinearMap.smul_apply,hc,Pi.smul_apply,smul_eq_mul,he,integral_const_mul]

theorem equal_kernel {K L : Plane → Plane → ℂ} {A : Op}
    (ha : kernelAction A K) (he : ∀ x y, K x y = L x y) : kernelAction A L := by
  have h : K = L := funext fun x ↦ funext fun y ↦ he x y
  rwa [← h]

#print axioms row_vector_exists
#print axioms row_operator_exists
#print axioms measured_row
#print axioms physical_gram
#print axioms kernel_unique
#print axioms scale_kernel
#print axioms equal_kernel

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
