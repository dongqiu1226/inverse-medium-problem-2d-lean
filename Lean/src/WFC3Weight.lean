import Helmholtz.Data

/-! The inhomogeneous H^(5/2) norm uses angular frequency 2πξ.
L² representatives for complex Fourier transforms are taken over volume. -/
noncomputable section
open Filter Set MeasureTheory Helmholtz.Data
open scoped Real FourierTransform Topology
namespace Helmholtz.Instability.Strip

def h52Weight (ξ : Plane) : ℝ := (1 + ‖(2*π:ℝ) • ξ‖^2)^(5/4:ℝ)

def weighted (f : Plane → ℂ) (ξ : Plane) : ℂ := h52Weight ξ • 𝓕 f ξ

theorem h52Weight_nonneg (ξ : Plane) : 0 ≤ h52Weight ξ := by
  unfold h52Weight
  positivity

theorem weighted_norm (f : Plane → ℂ) (ξ : Plane) :
    ‖weighted f ξ‖ = h52Weight ξ * ‖𝓕 f ξ‖ := by
  rw [weighted,norm_smul,Real.norm_of_nonneg (h52Weight_nonneg _)]

theorem weighted_continuous {f : Plane → ℂ} (hf : Integrable f) : Continuous (weighted f) := by
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  have hw : Continuous h52Weight := by
    unfold h52Weight
    exact (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 5/4)).comp
      (show Continuous (fun ξ : Plane => 1 + ‖(2*π:ℝ) • ξ‖^2) by fun_prop)
  exact hw.smul hc

theorem h52Weight_sq (ξ : Plane) :
    h52Weight ξ ^ 2 ≤ (1 + 2*π)^5 * (1+‖ξ‖)^5 := by
  have h : 1 + ‖(2*π:ℝ) • ξ‖^2 ≤ ((1 + 2*π) * (1+‖ξ‖))^2 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*π)]
    refine le_trans (b:= (1+2*π*‖ξ‖)^2) ?_ (pow_le_pow_left₀ (by positivity) ?_ 2)
    · nlinarith [mul_nonneg Real.pi_pos.le (norm_nonneg ξ)]
    · nlinarith [Real.pi_pos,norm_nonneg ξ]
  unfold h52Weight
  rw [← Real.rpow_mul_natCast (by positivity)]
  refine (Real.rpow_le_rpow (by positivity) h (by positivity)).trans_eq ?_
  rw [← Real.rpow_natCast_mul (by positivity),
    show ((2:ℕ):ℝ) * (5/4 * ((2:ℕ):ℝ)) = ((5:ℕ):ℝ) by norm_num,
    Real.rpow_natCast,mul_pow]

def sheetTail (ξ : Plane) : ℝ := ((1+‖ξ‖)^3)⁻¹

theorem sheetTail_nonneg (ξ : Plane) : 0 ≤ sheetTail ξ := by
  unfold sheetTail
  positivity

theorem sheetTail_integrable : Integrable sheetTail volume := by
  have h : (Module.finrank ℝ Plane : ℝ) < ((3:ℕ):ℝ) := by
    simp [Plane,finrank_euclideanSpace]
    <;> norm_num
  have hh := integrable_one_add_norm (μ:=volume) h
  refine hh.congr (Eventually.of_forall fun ξ => ?_)
  change (1+‖ξ‖)^(-((3:ℕ):ℝ)) = sheetTail ξ
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast]
  rfl

/-- An integral majorant suffices for both membership in L² and the
bound on the real inner product of complex-valued representatives. -/
theorem weighted_mem {f : Plane → ℂ} (hf : Integrable f)
    {g : Plane → ℝ} (hg : Integrable g) (hb : ∀ ξ, ‖weighted f ξ‖ * ‖weighted f ξ‖ ≤ g ξ) :
    MemLp (weighted f) 2 volume := by
  have hc := weighted_continuous hf
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
  refine hg.mono' (hc.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _),sq]
  exact hb ξ

abbrev HSpace := Lp (α:=Plane) ℂ 2 volume

theorem weighted_gram {f g : Plane → ℂ}
    (hf : MemLp (weighted f) 2 volume) (hg : MemLp (weighted g) 2 volume)
    {b : Plane → ℝ} (hb : Integrable b) (h : ∀ ξ, ‖weighted f ξ‖ * ‖weighted g ξ‖ ≤ b ξ) :
    |inner ℝ (hf.toLp _) (hg.toLp _)| ≤ ∫ ξ, b ξ := by
  rw [← Real.norm_eq_abs,L2.inner_def]
  apply norm_integral_le_of_norm_le hb
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with ξ hf' hg'
  rw [hf',hg']
  exact (norm_inner_le_norm _ _).trans (h ξ)

#print axioms h52Weight_nonneg
#print axioms weighted_norm
#print axioms weighted_continuous
#print axioms h52Weight_sq
#print axioms sheetTail_nonneg
#print axioms sheetTail_integrable
#print axioms weighted_mem
#print axioms weighted_gram
end Helmholtz.Instability.Strip
end
