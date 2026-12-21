import P1S5SignLaw
import P1S5Principal

/-!
Class C. Lemma 5.9, source/main.tex 3102–3112.
The mean of the true intercept derivative has the correct scaling.
The angular change of variables cancels both powers of secant.
-/
noncomputable section
namespace Helmholtz.P1S5Slice
open Helmholtz.Concentration Helmholtz.Concentration.Lines Helmholtz.Concentration.MetricPair
open Helmholtz.P1S5Angular Helmholtz.P1S5Cone Helmholtz.P1S5Flow
open MeasureTheory Real AddCircle Set
open scoped ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1450000

variable {G : Plane → ℂ} {c h : ℝ} {D : ℕ} {z : Plane}

theorem zero_mode {f : ℝ → ℂ} (hf : Continuous f) (hp : Function.Periodic f (2*π))
    (ht : ∀ t, f (t+π) = f t) :
    coeff f 0 = (π:ℂ)⁻¹ * (∫ t in -(π/2)..π/2, f t) := by
  have he := shifted_integral hf (-(π/2)) 1 (fun t => (ht t).trans (one_mul _).symm)
  rw [show -(π/2)+π=π/2 by ring] at he
  obtain ⟨w,rfl⟩ := descend hp hf
  rw [show coeff (asReal w) = fourierCoeff w from unroll w,
    fourierCoeff_eq_intervalIntegral w 0 (-(π/2))]
  simp only [neg_zero,fourier_zero,one_smul]
  change (1/(2*π):ℝ) • (∫ t in -(π/2)..-(π/2)+2*π, asReal w t) = _
  rw [he,Complex.real_smul]
  push_cast
  rw [div_eq_mul_inv,mul_inv]
  ring

theorem intercept_mean (hg : ConeDecay G c D) (hd : 5 ≤ D) (hh : h ∈ Ioc 0 1)
    (hz : ‖z‖ ≤ 1) (κ m : ℝ) :
    coeff (atPoint (generator G κ h m) 1 z) 0 =
    (π:ℂ)⁻¹ * (Complex.I * ((κ*h^m:ℝ):ℂ) * ∫ x, row G (z 0) 1 (z 1/h) x) := by
  have hu : (fun t => datum G κ h m z t 1 0) = atPoint (generator G κ h m) 1 z := by
    funext t
    simp only [datum,component,iteratedDeriv_zero]
  have ht := datum_cont hg (r:=1) (by omega) κ m hh hz 1 0 (by omega)
  rw [hu] at ht
  rw [zero_mode ht]
  · have he := angular_formula hg.2.1 (by omega : 1 ≤ D) hh.1 z 1 κ m 0
    have h₀ (t : ℝ) : osc 0 t = 1 := by simp [osc]
    simp only [Nat.cast_zero,mul_zero,h₀,one_mul,angle_one,pow_one] at he
    rw [mul_inv_cancel_right₀ (Complex.ofReal_ne_zero.mpr hh.1.ne')] at he
    rw [he]
  · intro t
    simp only [← hu,datum_periodic G κ h m z t]
  intro t
  simp [← hu,turn_data,turn]

theorem first_amplitude (hg : ConeDecay G c D) (hc : 0 < c) (hd : 5 ≤ D)
    (hh : h ∈ Ioc 0 1) (hz : ‖z‖ ≤ 1) (κ m : ℝ) :
    let a := coeff (atPoint (generator G κ h m) 1 z) 0
    Complex.I * ((a - conj a)/2) =
      ((2*κ*h^m*reconstructed (imagPart G) !₂[z 0,z 1/h]:ℝ):ℂ) := by
  dsimp only
  have hj (a : ℂ) : Complex.I * ((a-conj a)/2) = -(a.im:ℂ) := by
    rw [Complex.im_eq_sub_conj]
    simp only [div_eq_mul_inv,mul_inv,Complex.inv_I]
    ring
  have he := principal_profile hg hc (by omega) (z 0) (z 1/h)
  have hi := (row_decay hg (by omega : 1 < D) (z 0) (z 1/h)).int (by omega)
  have hr : (∫ σ : ℝ, row G (z 0) 1 (z 1/h) σ).re =
      -(2*π) * reconstructed (imagPart G) !₂[z 0,z 1/h] :=
    (Complex.reCLM.integral_comp_comm hi).symm.trans he
  rw [hj,intercept_mean hg hd hh hz,← Complex.ofReal_inv]
  simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,zero_mul,one_mul,mul_zero,zero_add,add_zero,sub_zero,hr]
  rw [← Complex.ofReal_neg]
  congr 1
  field_simp [pi_ne_zero]

#print axioms zero_mode
#print axioms intercept_mean
#print axioms first_amplitude
end Helmholtz.P1S5Slice
end
