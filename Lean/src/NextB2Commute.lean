import NextB2Envelope

/-! For q=ωv and p=χ/ω, the derivative of the Riesz commutator
has the same norm bound as the difference of the two degree-one
multipliers. The Fourier conventions are those of Mathlib. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Riesz (localKernel local_nonneg local_int)
open Helmholtz.P1S5Symbol (Symbol)
open MeasureTheory Filter FourierTransform
open scoped Real
set_option maxHeartbeats 2200000

variable {D A M : ℝ} {p F : SpectrumE}

def mismatch (p F : SpectrumE) (x z : Plane) :=
  𝓕 p (x-z)*F z - modulusE x*(𝓕 p (x-z)*(F z/modulusE z))

def bracket (p F : SpectrumE) (x : Plane) := ∫ z, mismatch p F x z

theorem magnitude_difference (x z : Plane) :
    ‖modulusE z - modulusE x‖ ≤ 2*π*‖x-z‖ := by
  rw [modulusE,modulusE,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    ← mul_sub,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2*π),norm_sub_rev]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le z x) (by positivity)

theorem mismatch_bound (hp : Symbol p D) (hd : 0 ≤ D)
    (F : SpectrumE) (x z : Plane) (hz : z ≠ 0) :
    root x*‖mismatch p F x z‖ ≤ kernel D (x-z)*rootMass negativeE F z +
      kernel D (x-z)*(localKernel z*‖F z‖) := by
  have hn := norm_pos_iff.mpr hz
  have hm : modulusE z ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity : 2*π*‖z‖ ≠ 0)
  have he : mismatch p F x z = 𝓕 p (x-z)*(modulusE z-modulusE x)*F z/modulusE z := by
    unfold mismatch
    field_simp <;> ring
  have hr := root_pos x
  rw [he,norm_div,norm_mul,norm_mul,show ‖modulusE z‖ = 2*π*‖z‖ from
    Complex.norm_of_nonneg (by positivity)]
  calc
    _ ≤ root x*(‖𝓕 p (x-z)‖*(2*π*‖x-z‖)*‖F z‖/(2*π*‖z‖)) := by
      gcongr
      exact magnitude_difference x z
    _ = (root x*‖𝓕 p (x-z)‖*‖x-z‖/‖z‖)*‖F z‖ := by field_simp <;> ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (principal_bound hp hd x z)
      (norm_nonneg (F z))).trans_eq (by
        rw [rootMass,negativeE,Real.sqrt_inv,root];ring)

theorem bracket_meas (hp : Symbol p D) (hf : Measurable F) :
    Measurable (bracket p F) := by
  have hc : Continuous (𝓕 p) := VectorFourier.fourierIntegral_continuous
    (L:=innerₗ Plane) Real.continuous_fourierChar continuous_inner hp.integrable
  have hm : Continuous modulusE := by unfold modulusE;fun_prop
  have he : Measurable (fun q : Plane × Plane => mismatch p F q.1 q.2) := by
    unfold SpectrumE at F
    unfold mismatch
    fun_prop
  exact he.stronglyMeasurable.integral_prod_right'.measurable

theorem local_total : Total localKernel (∫ x, localKernel x) :=
  ⟨local_nonneg,continuous_norm.measurable.inv.indicator measurableSet_closedBall,local_int,le_rfl⟩

theorem average_exists {K u : Majorant} (hk : Total K A) (hu : Square u M) :
    ∀ᵐ x ∂(volume : Measure Plane), Integrable (fun z => K (x-z)*u z) := by
  let mul := ContinuousLinearMap.mul ℝ ℝ
  filter_upwards [hu.int.ae_convolution_exists mul hk.int] with x hx
  have hh : Integrable (fun z => (u z)^2*K (x-z)) := hx
  have hi : Integrable (fun z => K (x-z)) := hk.int.comp_sub_left x
  refine (hi.fun_add hh).mono' ((hk.meas.comp (measurable_const.sub measurable_id)).mul
    hu.meas).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (mul_nonneg (hk.nonneg _) (hu.nonneg _))]
  nlinarith only [mul_nonneg (hk.nonneg (x-z))
    (show 0 ≤ 1+(u z)^2-u z by nlinarith [sq_nonneg (u z-1/2)])]

def errorFactor (D M : ℝ) :=
  (1+cost D) + M*((1+∫ z, localKernel z)*cost D)

theorem bracket_gain (hp : Symbol p D) (hd : 0 ≤ D) (hf : MassE F negativeE A)
    (hm : 0 ≤ M) (hl : ∀ᵐ z ∂(volume : Measure Plane),
      ‖z‖ ≤ 2 → ‖F z‖ ≤ M*A) :
    MassE (bracket p F) positiveE (errorFactor D M*A) := by
  let u := rootMass negativeE F
  have hu : Square u A := (negative_iff hf.meas).mpr hf
  obtain ⟨hk,hs⟩ := kernel_bounds hd
  have h₁ := hk.average hu
  have h₂ := local_total.average hs
  have ha := hf.pos
  have hh := h₁.add (h₂.scale (mul_nonneg hm ha))
  rw [show (1+cost D)*A + M*A*((1+∫ z, localKernel z)*cost D) =
    errorFactor D M*A by unfold errorFactor;ring] at hh
  apply (positive_iff (bracket_meas hp hf.meas)).mp
  refine hh.transfer (fun _ => by unfold rootMass;positivity)
    ((weight_continuous.measurable.sqrt).mul (bracket_meas hp hf.meas).norm) ?_
  let mul := ContinuousLinearMap.mul ℝ ℝ
  filter_upwards [average_exists hk hu,local_int.ae_convolution_exists mul hk.int] with x hx hi
  have hlo : Integrable (fun z => localKernel z*kernel D (x-z)) := hi
  have ht := hx.fun_add (hlo.const_mul (M*A))
  rw [average_swap,average,← integral_const_mul,← integral_add hx (hlo.const_mul _)]
  change root x * ‖∫ z, mismatch p F x z‖ ≤ _
  rw [← Real.norm_of_nonneg (root_pos x).le,← norm_smul,← integral_smul]
  refine norm_integral_le_of_norm_le ht ?_
  filter_upwards [hl,(show ∀ᵐ z : Plane, z ≠ 0 from ae_iff.mpr (by simp))] with z hz hz'
  rw [norm_smul,Real.norm_of_nonneg (root_pos x).le]
  by_cases h : ‖z‖ ≤ 2
  · refine (mismatch_bound hp hd F x z hz').trans (add_le_add le_rfl ?_)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hz h)
      (local_nonneg z)) (hk.nonneg _)).trans_eq (by ring)
  have hnot : z ∉ Metric.closedBall (0:Plane) 2 := by simpa [Metric.mem_closedBall] using h
  simpa [P1S5Riesz.localKernel,hnot,u] using mismatch_bound hp hd F x z hz'

end Helmholtz.Simple.Upper.HalfOrder
end
