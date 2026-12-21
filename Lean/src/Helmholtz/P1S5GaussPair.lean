import Helmholtz.P1S5Gauss

/-!
Class C. Lemma 5.5, source/main.tex 1659–1663.
At every real scale the physical Gaussian pairing equals a positive
Fourier integral. The computation uses integrable samples only.
-/
noncomputable section
namespace Helmholtz.P1S5Riesz
open Helmholtz.Data MeasureTheory FourierTransform Real Filter
open scoped ComplexConjugate
set_option maxHeartbeats 1250000

def phase (x ξ : Plane) := Complex.exp ((↑(-2 * π * inner ℝ x ξ)) * Complex.I)
def entry (w : Plane → ℝ) (ξ x : Plane) := phase x ξ * (w x : ℂ)
def tensor (w : Plane → ℝ) (s : ℝ) (p : Plane × Plane) (ξ : Plane) :=
  (entry w ξ p.1 * conj (entry w ξ p.2)) * gauss (-s) ξ

theorem phase_norm (x ξ : Plane) : ‖phase x ξ‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_sub (x y ξ : Plane) : phase x ξ * conj (phase y ξ) = phase ξ (x-y) := by
  unfold phase
  rw [← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    ← Complex.exp_add,real_inner_comm (x-y) ξ,inner_sub_left]
  congr 1
  push_cast
  ring

theorem tensor_point (w : Plane → ℝ) (s : ℝ) (p : Plane × Plane) (ξ : Plane) :
    tensor w s p ξ = ((w p.1*w p.2:ℝ):ℂ) * (phase ξ (p.1-p.2)*gauss (-s) ξ) := by
  rw [← phase_sub,Complex.ofReal_mul,tensor,entry,entry,map_mul,Complex.conj_ofReal]
  ring

theorem tensor_int {w : Plane → ℝ} (hw : Integrable w) (s : ℝ) :
    Integrable (Function.uncurry (tensor w s)) ((volume.prod volume).prod volume) := by
  have hh : Continuous (fun p : (Plane × Plane) × Plane => phase p.2 (p.1.1-p.1.2)) := by
    unfold phase
    fun_prop
  have hi := hw.mul_prod hw
  have hg := gauss_integrable (-s)
  refine (hi.norm.mul_prod hg.norm).mono' ?_ ?_
  · have hf : Function.uncurry (tensor w s) = fun p : (Plane × Plane) × Plane =>
        ((w p.1.1*w p.1.2 : ℝ):ℂ) * (phase p.2 (p.1.1-p.1.2) * gauss (-s) p.2) := by
      funext p
      exact tensor_point w s p.1 p.2
    rw [hf]
    exact hi.ofReal.aestronglyMeasurable.comp_fst.mul
      (hh.aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_snd)
  filter_upwards with p
  rw [Function.uncurry,tensor_point,norm_mul,norm_mul,phase_norm,one_mul,Complex.norm_real]

theorem tensor_physical (w : Plane → ℝ) (s : ℝ) (p : Plane × Plane) :
    (∫ ξ, tensor w s p ξ) = ((w p.1 * w p.2 * kernel s (p.1-p.2) : ℝ) : ℂ) := by
  simp_rw [tensor_point,integral_const_mul]
  have h := congrFun (gauss_fourier (-s)) (p.1-p.2)
  rw [neg_neg,Real.fourier_eq'] at h
  rw [Complex.ofReal_mul (w p.1*w p.2) (kernel s (p.1-p.2))]
  exact congrArg (fun t : ℂ => ((w p.1*w p.2:ℝ):ℂ)*t) h

theorem tensor_spectral (w : Plane → ℝ) (s : ℝ) (ξ : Plane) :
    (∫ p, tensor w s p ξ ∂(volume.prod volume)) =
      ((‖𝓕 (fun x => (w x : ℂ)) ξ‖^2 * kernel (-s) ξ : ℝ) : ℂ) := by
  unfold tensor
  rw [integral_mul_const,integral_prod_mul (entry w ξ) (fun y => conj (entry w ξ y)),
    integral_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_mul]
  rw [Real.fourier_eq']
  rfl

theorem gaussian_pair {w : Plane → ℝ} (hw : Integrable w) (s : ℝ) :
    (∫ p : Plane × Plane, w p.1 * w p.2 * kernel s (p.1-p.2) ∂(volume.prod volume)) =
      ∫ ξ, ‖𝓕 (fun x => (w x : ℂ)) ξ‖^2 * kernel (-s) ξ := by
  have ht := integral_integral_swap (tensor_int hw s)
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,← integral_complex_ofReal]
  simpa only [tensor_physical,tensor_spectral] using ht

#print axioms phase_norm
#print axioms phase_sub
#print axioms tensor_point
#print axioms tensor_int
#print axioms tensor_physical
#print axioms tensor_spectral
#print axioms gaussian_pair
end Helmholtz.P1S5Riesz
end
