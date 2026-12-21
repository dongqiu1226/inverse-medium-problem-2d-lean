import Helmholtz.P1S4Lead
import Helmholtz.P1S4Mode

/-! Lemma 4.4, C. Check the h normalization of the left
quantization. The definition uses the actual L² Fourier transform
and a right-hand multiplier on the input. -/
noncomputable section
open Set Filter MeasureTheory FourierTransform
open Helmholtz.Data Helmholtz.ShortSymbol Helmholtz.Interfaces
open Helmholtz.P1S4Wave Helmholtz.P1S4Mode
open scoped Real
namespace Helmholtz.P1S4Quantize

def kernel (a : Symbol) (h : ℝ) (L : Plane → ℂ) (p : Plane × Plane) : ℂ :=
  ↑(h⁻¹^2) * inverse a p.1 (h⁻¹ • (p.1-p.2)) * L p.2

def scaled (a : Symbol) (h : ℝ) (x ξ : Plane) : ℂ := a x ((2*π*h) • ξ)

def Quantized (a : Symbol) (h : ℝ) (L : Plane → ℂ) (Q : Op) : Prop :=
  ∀ f : State, ∃ g : State,
    (∀ᵐ y : Plane ∂volume, g y = L y * f y) ∧
    (∀ᵐ x : Plane ∂volume, Q f x = ∫ ξ, mode x ξ * scaled a h x ξ * 𝓕 g ξ)

theorem row_kernel {h : ℝ} (hh : 0 < h)
    (a : Symbol) (L : Plane → ℂ) (x y : Plane) :
    row (scaled a h x) x y * L y = kernel a h L (x,y) := by
  let F := fun ξ => osc (h⁻¹ • (x-y)) ξ * ↑(a x ξ)
  have he (ξ : Plane) :
      mode (x-y) ξ * scaled a h x ξ = F ((2*π*h) • ξ) := by
    simp only [F,mode_eq,osc,scaled,real_inner_smul_left,real_inner_smul_right]
    congr 4
    field_simp
  have ht : 0 < 2*π*h := by positivity
  unfold row
  simp_rw [he]
  rw [Measure.integral_comp_smul_of_nonneg volume F _ (hR := ht.le),
    finrank_euclideanSpace_fin,Complex.real_smul]
  change ↑(((2*π*h)^2:ℝ)⁻¹) * (∫ ξ, F ξ) * L y =
    ↑((h⁻¹^2):ℝ) * (↑(((2*π)^2:ℝ)⁻¹) * (∫ ξ, F ξ)) * L y
  rw [mul_pow,mul_inv,inv_pow,Complex.ofReal_mul]
  ring

theorem kernel_measurable {a : Symbol} (ha : Continuous (Function.uncurry a))
    (h : ℝ) {L : Plane → ℂ} (hL : Measurable L) :
    Measurable (kernel a h L) := by
  have hc : Continuous (fun q : (Plane × Plane) × Plane =>
      osc (h⁻¹ • (q.1.1-q.1.2)) q.2 * ↑(a q.1.1 q.2)) :=
    (osc_continuous.comp (show Continuous (fun q : (Plane × Plane) × Plane =>
      (h⁻¹ • (q.1.1-q.1.2),q.2)) by fun_prop)).mul
      (Complex.continuous_ofReal.comp (ha.comp (show Continuous
        (fun q : (Plane × Plane) × Plane => (q.1.1,q.2)) by fun_prop)))
  have hi := (hc.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  exact (measurable_const.mul (measurable_const.mul hi)).mul (hL.comp measurable_snd)

theorem quantized_rep {a : Symbol} {h : ℝ} {L : Plane → ℂ} {Q : Op}
    (hh : 0 < h) (ha : ∀ x, Integrable (fun ξ => (a x ξ : ℂ))) (hq : Quantized a h L Q) :
    Represents Q (kernel a h L) := by
  intro f hf
  obtain ⟨R,hR⟩ := hf
  obtain ⟨g,hg,hQ⟩ := hq f
  have hg' : Integrable (⇑g) := by
    apply (integrableOn_Lp_of_measure_ne_top g (by norm_num : (1:ENNReal) ≤ 2)
      ((isCompact_closedBall (0:Plane) R).measure_lt_top.ne)).integrable_of_ae_notMem_eq_zero
    filter_upwards [hg,hR] with y hy hfy hy'
    rw [Metric.mem_closedBall,dist_zero_right] at hy'
    rw [hy,hfy (le_of_not_ge hy'),mul_zero]
  have ht : 0 < 2*π*h := by positivity
  filter_upwards [hQ] with x hx
  have hai : Integrable (scaled a h x) := (ha x).comp_smul ht.ne'
  obtain ⟨hi,he⟩ := physical x hai g hg'
  have heq : (fun y => row (scaled a h x) x y * g y) =ᵐ[volume]
      (fun y => kernel a h L (x,y) * f y) := by
    filter_upwards [hg] with y hy
    rw [hy,← mul_assoc,row_kernel hh]
  exact ⟨hi.congr heq,hx.trans (he.trans (integral_congr_ae heq))⟩

#print axioms row_kernel
#print axioms kernel_measurable
#print axioms quantized_rep
end Helmholtz.P1S4Quantize
end
