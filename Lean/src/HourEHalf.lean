import HourEDerived
import HourCutEnergy

/-! main.tex 1715–1719. Estimates for a truncated spectrum. Work
with the full inhomogeneous weight in cyclic coordinates. The
inverse-weight mass is O(R), including the origin. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open Helmholtz.Paper.Schur (polarFactor polar_nonneg)
open MeasureTheory Set Filter Metric
open scoped Real
set_option maxHeartbeats 2400000

abbrev SpectrumE := Plane → ℂ
def negativeE (ξ : Plane) := (weight ξ)⁻¹
def positiveE (ξ : Plane) := weight ξ

structure MassE (F : SpectrumE) (w : Plane → ℝ) (A : ℝ) : Prop where
  pos : 0 ≤ A
  meas : Measurable F
  int : Integrable (fun ξ => w ξ * ‖F ξ‖^2)
  bound : (∫ ξ, w ξ * ‖F ξ‖^2) ≤ A^2

variable {F G : SpectrumE} {A B C R : ℝ}

theorem weightE_pos (ξ : Plane) : 0 < weight ξ := zero_lt_one.trans_le (weight_one ξ)

theorem normRealE (f : Contrast) : ‖f‖^2 = ∫ x, (f x)^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

theorem csE {f g : Plane → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hi : Integrable (fun ξ => f ξ^2)) (hj : Integrable (fun ξ => g ξ^2))
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hu : (∫ ξ, f ξ^2) ≤ A^2) (hv : (∫ ξ, g ξ^2) ≤ B^2) :
    Integrable (fun ξ => f ξ*g ξ) ∧ (∫ ξ, f ξ*g ξ) ≤ A*B := by
  have hm := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hi
  have hn := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr hj
  let u : Contrast := hm.toLp f
  let v : Contrast := hn.toLp g
  have hu' : ‖u‖ ≤ A := by
    apply le_of_sq_le_sq _ ha
    rw [normRealE]
    exact (integral_congr_ae (hm.coeFn_toLp.mono fun x hx => congrArg (· ^ 2) hx)).trans_le hu
  have hv' : ‖v‖ ≤ B := by
    apply le_of_sq_le_sq _ hb
    rw [normRealE]
    exact (integral_congr_ae (hn.coeFn_toLp.mono fun x hx => congrArg (· ^ 2) hx)).trans_le hv
  have he : (fun ξ => f ξ*g ξ) =ᵐ[volume] fun ξ => inner ℝ (u ξ) (v ξ) := by
    filter_upwards [hm.coeFn_toLp,hn.coeFn_toLp] with x hx hy
    change f x*g x = inner ℝ (hm.toLp f x) (hn.toLp g x)
    rw [hx,hy,Real.inner_apply,mul_comm]
  refine ⟨(L2.integrable_inner (𝕜:=ℝ) u v).congr he.symm,?_⟩
  rw [integral_congr_ae he,← L2.inner_def]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact (norm_inner_le_norm (𝕜:=ℝ) u v).trans (mul_le_mul hu' hv' (norm_nonneg _) ha)

theorem energyE_middle (hf : MassE F negativeE A) (hg : MassE F positiveE B) :
    Integrable (fun ξ => ‖F ξ‖^2) ∧ (∫ ξ, ‖F ξ‖^2) ≤ A*B := by
  let f := fun ξ => Real.sqrt (negativeE ξ)*‖F ξ‖
  let g := fun ξ => Real.sqrt (positiveE ξ)*‖F ξ‖
  have h₁ : (fun ξ => f ξ^2) = fun ξ => negativeE ξ*‖F ξ‖^2 := by
    funext ξ
    unfold f negativeE
    rw [mul_pow,Real.sq_sqrt (inv_nonneg.mpr (weightE_pos _).le)]
  have h₂ : (fun ξ => g ξ^2) = fun ξ => positiveE ξ*‖F ξ‖^2 := by
    funext ξ
    unfold g positiveE
    rw [mul_pow,Real.sq_sqrt (weightE_pos _).le]
  have h₃ : (fun ξ => f ξ*g ξ) = fun ξ => ‖F ξ‖^2 := by
    funext ξ
    have h := Real.sqrt_pos.mpr (weightE_pos ξ)
    unfold f g negativeE positiveE
    rw [Real.sqrt_inv,mul_mul_mul_comm,inv_mul_cancel₀ h.ne',one_mul,sq]
  rw [← h₃]
  apply csE (f:=f) (g:=g) ((weight_continuous.measurable.inv.sqrt).mul hf.meas.norm)
    (weight_continuous.measurable.sqrt.mul hf.meas.norm)
    (by rw [h₁]; exact hf.int) (by rw [h₂]; exact hg.int) hf.pos hg.pos
  · rw [h₁]; exact hf.bound
  · rw [h₂]; exact hg.bound

theorem weightE_radius (hr : 1 ≤ R) {ξ : Plane} (h : ‖ξ‖ < R) :
    weight ξ ≤ (1+2*π)*R := by
  have hp := zero_lt_one.trans_le hr
  apply Real.sqrt_le_iff.mpr
  have ht : (2*π*‖ξ‖)^2 ≤ (2*π*R)^2 :=
    pow_le_pow_left₀ (by positivity) (by gcongr) _
  exact ⟨by positivity,by nlinarith only [ht,show 1 ≤ R^2 from one_le_pow₀ hr, mul_nonneg Real.pi_pos.le (sq_nonneg R)]⟩

structure BandE (φ : SpectrumE) (B R : ℝ) : Prop where
  pos : 0 ≤ B
  meas : Measurable φ
  size : ∀ ξ, ‖φ ξ‖ ≤ B
  support : ∀ ξ, R ≤ ‖ξ‖ → φ ξ = 0

variable {φ : SpectrumE}

theorem BandE.low (h : BandE φ B R) (hr : 1 ≤ R) (hf : MassE F negativeE A) :
    MassE (φ*F) negativeE (B*A) ∧
      MassE (φ*F) positiveE ((1+2*π)*R*(B*A)) := by
  have hp := zero_lt_one.trans_le hr
  have ha := hf.pos
  have hb := h.pos
  have hw (ξ : Plane) : 0 ≤ negativeE ξ := inv_nonneg.mpr (weightE_pos _).le
  have hm := h.meas.mul hf.meas
  have h₁ (ξ : Plane) : negativeE ξ*‖(φ*F) ξ‖^2 ≤ B^2*(negativeE ξ*‖F ξ‖^2) := by
    rw [Pi.mul_apply,norm_mul,mul_pow,mul_left_comm (B^2)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h.size _) 2)
        (sq_nonneg _)) (hw _)
  have hi := hf.int.const_mul (B^2)
  have hu : MassE (φ*F) negativeE (B*A) := by
    refine ⟨by positivity,hm,hi.mono_nonneg
      (weight_continuous.measurable.inv.mul (hm.norm.pow_const 2)).aestronglyMeasurable
      (Eventually.of_forall fun ξ => mul_nonneg (hw ξ) (sq_nonneg _))
      (Eventually.of_forall h₁),?_⟩
    have hj := hi.mono_nonneg
      (weight_continuous.measurable.inv.mul (hm.norm.pow_const 2)).aestronglyMeasurable
      (Eventually.of_forall fun ξ => mul_nonneg (hw ξ) (sq_nonneg _))
      (Eventually.of_forall h₁)
    refine (integral_mono hj hi h₁).trans ?_
    rw [integral_const_mul,mul_pow]
    exact mul_le_mul_of_nonneg_left hf.bound (sq_nonneg _)
  let K := (1+2*π)*R
  have h₂ (ξ : Plane) : positiveE ξ*‖(φ*F) ξ‖^2 ≤
      K^2*(negativeE ξ*‖(φ*F) ξ‖^2) := by
    rcases le_or_gt R ‖ξ‖ with hx|hx
    · simp [h.support ξ hx]
    have ht := weightE_pos ξ
    have hz := pow_le_pow_left₀ ht.le (weightE_radius hr hx) 2
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold positiveE negativeE
    rw [← div_eq_mul_inv,le_div_iff₀ ht,← sq]
    exact hz
  have hk := hu.int.const_mul (K^2)
  have hj := hk.mono_nonneg
    (weight_continuous.measurable.mul (hm.norm.pow_const 2)).aestronglyMeasurable
    (Eventually.of_forall fun ξ => mul_nonneg (weightE_pos ξ).le (sq_nonneg _))
    (Eventually.of_forall h₂)
  refine ⟨hu,⟨by positivity,hm,hj,?_⟩⟩
  refine (integral_mono hj hk h₂).trans ?_
  rw [integral_const_mul,mul_pow ((1+2*π)*R)]
  exact mul_le_mul_of_nonneg_left hu.bound (sq_nonneg _)

theorem BandE.high (h : BandE φ B R) (hf : MassE F positiveE A) :
    MassE (φ*F) positiveE (B*A) := by
  have ha := hf.pos
  have hb := h.pos
  have hm := h.meas.mul hf.meas
  have h₁ (ξ : Plane) : positiveE ξ*‖(φ*F) ξ‖^2 ≤ B^2*(positiveE ξ*‖F ξ‖^2) := by
    rw [Pi.mul_apply,norm_mul,mul_pow,mul_left_comm (B^2)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h.size _) 2)
        (sq_nonneg _)) (weightE_pos _).le
  have hi := hf.int.const_mul (B^2)
  have hj := hi.mono_nonneg
    (weight_continuous.measurable.mul (hm.norm.pow_const 2)).aestronglyMeasurable
    (Eventually.of_forall fun ξ => mul_nonneg (weightE_pos ξ).le (sq_nonneg _))
    (Eventually.of_forall h₁)
  refine ⟨by positivity,hm,hj,?_⟩
  refine (integral_mono hj hi h₁).trans ?_
  rw [integral_const_mul,mul_pow]
  exact mul_le_mul_of_nonneg_left hf.bound (sq_nonneg _)

def bernsteinE := Real.sqrt (polarFactor+1)

theorem bernsteinE_pos : 0 < bernsteinE :=
  Real.sqrt_pos.mpr (by linarith [polar_nonneg])

theorem energyE_sup (hr : 0 < R) (hf : MassE F positiveE A)
    (hs : ∀ ξ, R ≤ ‖ξ‖ → F ξ = 0) :
    Integrable F ∧ (∫ ξ, ‖F ξ‖) ≤ bernsteinE*R^((1:ℝ)/2)*A := by
  obtain ⟨hi,he⟩ := core_mass (inv_pos.mpr hr)
  let f := fun ξ : Plane => Real.sqrt (core R⁻¹ ‖ξ‖)
  let g := fun ξ => Real.sqrt (positiveE ξ)*‖F ξ‖
  have h₁ : (fun ξ => f ξ^2) = fun ξ => core R⁻¹ ‖ξ‖ := by
    funext ξ
    exact Real.sq_sqrt (core_nonneg _ (norm_nonneg _))
  have h₂ : (fun ξ => g ξ^2) = fun ξ => positiveE ξ*‖F ξ‖^2 := by
    funext ξ
    unfold g positiveE
    rw [mul_pow,Real.sq_sqrt (weightE_pos _).le]
  have hp := polar_nonneg
  have hb := bernsteinE_pos
  have hv : (∫ ξ, f ξ^2) ≤ (bernsteinE*R^((1:ℝ)/2))^2 := by
    rw [h₁,mul_pow,bernsteinE,Real.sq_sqrt (by positivity),← Real.sqrt_eq_rpow,
      Real.sq_sqrt hr.le]
    rw [inv_inv] at he
    linarith
  obtain ⟨hj,hk⟩ := csE (f:=f) (g:=g) (A:=bernsteinE*R^((1:ℝ)/2)) ((core_measurable R⁻¹).comp measurable_norm).sqrt
    (weight_continuous.measurable.sqrt.mul hf.meas.norm) (by rw [h₁]; exact hi)
    (by rw [h₂]; exact hf.int) (by positivity) hf.pos hv (by rw [h₂]; exact hf.bound)
  have hd : ∀ᵐ ξ ∂(volume : Measure Plane), ‖F ξ‖ ≤ f ξ*g ξ := by
    filter_upwards [show ∀ᵐ ξ : Plane, ξ ≠ 0 from ae_iff.mpr (by simp)] with ξ hx
    rcases le_or_gt R ‖ξ‖ with h|h
    · simp [g,hs ξ h]
    have hn := norm_pos_iff.mpr hx
    have hw := Real.sqrt_le_sqrt (weight_large ξ)
    have ht := Real.sqrt_pos.mpr hn
    unfold f g positiveE core
    rw [inv_inv,indicator_of_mem (mem_Iio.mpr h),Real.sqrt_inv,← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) ((le_inv_mul_iff₀ ht).mpr (by simpa using hw))
  have hn := hj.mono_nonneg hf.meas.norm.aestronglyMeasurable
    (Eventually.of_forall fun _ => norm_nonneg _) hd
  exact ⟨hn.mono' hf.meas.aestronglyMeasurable (Eventually.of_forall fun _ => le_rfl),(integral_mono_ae hn hj hd).trans hk⟩

end Helmholtz.Simple.Upper
end
