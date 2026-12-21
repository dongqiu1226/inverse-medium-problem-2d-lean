import HourEConvolution
import RayMultipliers

/-! The differentiated multiplier uses two unit direction factors.
The singular value at zero is harmless and the multiplier identity
holds pointwise there as well. -/
noncomputable section
namespace Helmholtz.Simple.Upper
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Simple.PhaseLift Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Simple.OpticalComparison (period)
open MeasureTheory Set Filter Metric FourierTransform
open scoped Real ENNReal
set_option maxHeartbeats 2500000

variable {s : Survey} {a : Medium} {F G : SpectrumE} {A C R : ℝ} {l : ℕ}

theorem BandE.integrable (h : BandE F A R) : Integrable F := by
  have hi : Integrable ((closedBall (0:Plane) R).indicator (fun _ => A)) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  apply hi.mono' h.meas.aestronglyMeasurable
  filter_upwards with ξ
  by_cases hx : ξ ∈ closedBall (0:Plane) R
  · rw [indicator_of_mem hx]
    exact h.size ξ
  have hh : R ≤ ‖ξ‖ := (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hx)).le
  rw [indicator_of_notMem hx,h.support ξ hh,norm_zero]

theorem BandE.product (h : BandE F A R) (hg : Integrable G) :
    Integrable (F*𝓕 G) := by
  have ht : Continuous (𝓕 G) := VectorFourier.fourierIntegral_continuous
    (L:=innerₗ Plane) Real.continuous_fourierChar continuous_inner hg
  refine (h.integrable.norm.mul_const (∫ y, ‖G y‖)).mono'
    (h.meas.mul ht.measurable).aestronglyMeasurable ?_
  filter_upwards with ξ
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_left
    (VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
      (innerₗ Plane) G ξ) (norm_nonneg _)

theorem modulusE_band (l : ℕ) (hr : 1 ≤ R) :
    BandE (maskE l R*modulusE) (budgetE l*((1+2*π)*R)) R := by
  have hp := zero_lt_one.trans_le hr
  have hz := budgetE_pos l
  have h := maskE_band l hp
  have hm : Continuous modulusE := by unfold modulusE; fun_prop
  refine ⟨by positivity,h.meas.mul hm.measurable,?_,maskE_support l hp _⟩
  intro ξ
  rcases le_or_gt R ‖ξ‖ with he|he
  · rw [maskE_support l hp _ ξ he,norm_zero]; positivity
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul (h.size _) ((modulusE_bound ξ).trans (weightE_radius hr he))
    (norm_nonneg _) hz.le

def dSymbolE (j : Fin 2) (ξ : Plane) : ℂ := Complex.I*((2*π*ξ j : ℝ):ℂ)
def lSymbolE (j : Fin 2) (ξ : Plane) : ℂ := -Complex.I*((dirFactor j).symbol ξ:ℂ)

theorem lSymbolE_bound (j : Fin 2) (ξ : Plane) : ‖lSymbolE j ξ‖ ≤ 1 := by
  rw [lSymbolE,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (dirFactor j).bound ξ

theorem lSymbolE_band (l : ℕ) (hr : 0 < R) (j : Fin 2) :
    BandE (maskE l R*lSymbolE j) (budgetE l) R := by
  have h := maskE_band l hr
  have hm : Measurable (lSymbolE j) := by unfold lSymbolE dirFactor; dsimp; fun_prop
  refine ⟨h.pos,h.meas.mul hm,?_,maskE_support l hr _⟩
  intro ξ
  rw [Pi.mul_apply,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (lSymbolE_bound j ξ)).trans (h.size ξ)

theorem multiplierE_identity (ξ : Plane) :
    lSymbolE 0 ξ*dSymbolE 0 ξ + lSymbolE 1 ξ*dSymbolE 1 ξ = modulusE ξ := by
  have h (j : Fin 2) : lSymbolE j ξ*dSymbolE j ξ =
      ((ξ j/‖ξ‖*(2*π*ξ j):ℝ):ℂ) := by
    change (-Complex.I*((ξ j/‖ξ‖ : ℝ):ℂ))*(Complex.I*((2*π*ξ j:ℝ):ℂ)) = _
    rw [mul_mul_mul_comm,neg_mul,Complex.I_mul_I,neg_neg,one_mul,← Complex.ofReal_mul]
  rw [h,h,← Complex.ofReal_add,modulusE]
  congr 1
  by_cases hξ : ξ = 0
  · simp [hξ]
  have hn := norm_pos_iff.mpr hξ
  field_simp
  nlinarith only [plane_square ξ]

theorem gradientE_convolution (hr : 1 ≤ R) (l : ℕ) {D : Fin 2 → SpectrumE}
    (hi : ∀ j, Integrable (D j)) (hd : ∀ j, 𝓕 (D j) = dSymbolE j*𝓕 F) (x : Plane) :
    inverseE (maskE l R*(modulusE*𝓕 F)) x =
      (∫ y, (𝓕⁻ (maskE l R*lSymbolE 0) (x-y)*D 0 y).re) +
      (∫ y, (𝓕⁻ (maskE l R*lSymbolE 1) (x-y)*D 1 y).re) := by
  have hp := zero_lt_one.trans_le hr
  have hu (j : Fin 2) := lSymbolE_band l hp j
  rw [← inverseE_convolve (hu 0).integrable (hi 0),← inverseE_convolve (hu 1).integrable (hi 1),
    ← inverseE_add ((hu 0).product (hi 0)) ((hu 1).product (hi 1)),hd,hd]
  congr 1
  funext ξ
  simp only [Pi.mul_apply,Pi.add_apply,← multiplierE_identity ξ]
  ring

def kernelE (l : ℕ) (R : ℝ) := inverseE (maskE l R*modulusE)
def rieszE (l : ℕ) (R : ℝ) (x : Plane) (j : Fin 2) :=
  inverseE (maskE l R*lSymbolE j) x

theorem inverseE_cont (hi : Integrable F) : Continuous (inverseE F) := by
  have ht : Continuous (𝓕 F) := VectorFourier.fourierIntegral_continuous
    (L:=innerₗ Plane) Real.continuous_fourierChar continuous_inner hi
  unfold inverseE
  simp only [Real.fourierInv_eq_fourier_neg]
  exact Complex.continuous_re.comp (ht.comp continuous_neg)

theorem kernelE_cont (l : ℕ) (hr : 1 ≤ R) : Continuous (kernelE l R) :=
  inverseE_cont (modulusE_band l hr).integrable

theorem rieszE_cont (l : ℕ) (hr : 1 ≤ R) (j : Fin 2) :
    Continuous (fun x => rieszE l R x j) :=
  inverseE_cont (lSymbolE_band l (zero_lt_one.trans_le hr) j).integrable

variable {e : EndpointE s C} {k : MultiplierProbe s.D C} {w : Phase}

structure DifferentiatedE (p : BackprojectionE s a C e k) (w : Phase)
    (r : RieszRowsE s a C) where
  D : Fin 2 → SpectrumE
  first : ∀ j, Integrable (D j)
  real : ∀ j, ∀ᵐ y ∂(volume : Measure Plane), (D j y).im = 0
  derivative : ∀ j, 𝓕 (D j) = dSymbolE j*𝓕 (p.spatial (e.read w))
  half : ∀ j, MassE (𝓕 (D j)) positiveE ((C*sobOne (period s.b) w)/2)
  change : ∀ f : Fin 2 → Plane → ℝ, (∀ j, Continuous (f j)) →
    (∫ y, f 0 y*(D 0 y).re) + (∫ y, f 1 y*(D 1 y).re) =
      ∫ q, (∫ t in Ioc 0 (RayForms.actualExit s.b a q),
        ∑ j : Fin 2, f j (rayE s a q t)*jetPairE w (e.pt q) (r.coeff q t j))
          ∂incomingMeasure s.b

theorem DifferentiatedE.riesz {p : BackprojectionE s a C e k} {r : RieszRowsE s a C}
    (h : DifferentiatedE p w r) (hr : 1 ≤ R) (x : Plane)
    (hk : r.kernel R = rieszE l R) :
    inverseE (maskE l R*p.filter.op (e.read w)) x = r.output e w R x := by
  let f := fun j y => rieszE l R (x-y) j
  have he (j : Fin 2) :
      (∫ y, (𝓕⁻ (maskE l R*lSymbolE j) (x-y)*h.D j y).re) = ∫ y, f j y*(h.D j y).re := by
    apply integral_congr_ae
    filter_upwards [h.real j] with y hy
    rw [Complex.mul_re,hy,mul_zero,sub_zero] <;> rfl
  change inverseE (maskE l R*(modulusE*𝓕 (p.spatial (e.read w)))) x = _
  rw [gradientE_convolution hr l h.first h.derivative,he,he,
    h.change f (fun j => (rieszE_cont l hr j).comp (continuous_const.sub continuous_id))]
  unfold RieszRowsE.output RieszRowsE.row
  rw [hk]

end Helmholtz.Simple.Upper
end
