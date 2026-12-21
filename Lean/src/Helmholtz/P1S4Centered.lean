import Helmholtz.P1S4Mode
import Helmholtz.P1Quarter

/-! Lemma 4.4, C. Centering in physical space is implemented
by a linear phase in Fourier space. Differentiating the phase
exactly cancels the contribution of the center to the moment. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap FourierTransform
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Mode
open scoped Real LineDeriv SchwartzMap
namespace Helmholtz.P1S4Centered

def linear (p : Plane) : Plane →L[ℝ] ℂ :=
  -(2 * (π:ℂ) * Complex.I) • (Complex.ofRealCLM ∘L innerSL ℝ p)

def phase (p ξ : Plane) := Complex.exp (linear p ξ)
def shift (w : 𝓢(Plane,ℂ)) (p v : Plane) := ∂_{v} w - linear p v • w

theorem phase_eq (p ξ : Plane) : phase p ξ = mode (-p) ξ := by
  rw [phase,mode_eq,inner_neg_left,linear,smul_apply,comp_apply,Complex.ofRealCLM_apply,
    innerSL_apply_apply,smul_eq_mul]
  congr 1
  push_cast
  ring

theorem norm_phase (p ξ : Plane) : ‖phase p ξ‖ = 1 := by rw [phase_eq,mode_norm]

theorem shifted {w : 𝓢(Plane,ℂ)} {p : Plane} {b : Plane → ℂ} (hb : Differentiable ℝ b)
    (hw : ∀ ξ, w ξ = phase p ξ * b ξ) (v ξ : Plane) :
    shift w p v ξ = phase p ξ * fderiv ℝ b ξ v := by
  have hd : HasFDerivAt (phase p) (phase p ξ • linear p) ξ :=
    (linear p).hasFDerivAt.cexp
  have he := (hd.mul (hb ξ).hasFDerivAt).fderiv
  have hf : ⇑w = phase p * b := funext hw
  rw [shift,_root_.sub_apply,_root_.smul_apply,SchwartzMap.lineDerivOp_apply_eq_fderiv,
    hf,he]
  simp only [add_apply,smul_apply,smul_eq_mul,Pi.mul_apply]
  ring

theorem inverse (w : 𝓢(Plane,ℂ)) (p v x : Plane) :
    (𝓕⁻ (shift w p v)) x = linear (x-p) v * (𝓕⁻ w) x := by
  have hi : (inner ℝ · v).HasTemperateGrowth := by fun_prop
  rw [shift,sub_eq_add_neg,fourierInv_add,fourierInv_neg,← sub_eq_add_neg,fourierInv_smul,SchwartzMap.fourierInv_lineDerivOp_eq,
    _root_.sub_apply,_root_.smul_apply,_root_.smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply hi]
  simp only [linear,smul_apply,comp_apply,Complex.ofRealCLM_apply,innerSL_apply_apply,
    smul_eq_mul,Complex.real_smul,inner_sub_left,Complex.ofReal_sub]
  ring

theorem norm_inverse (w : 𝓢(Plane,ℂ)) (p v x : Plane) :
    ‖(𝓕⁻ (shift w p v)) x‖ = 2*π*|inner ℝ (x-p) v| * ‖(𝓕⁻ w) x‖ := by
  rw [inverse,norm_mul,linear,smul_apply,comp_apply,Complex.ofRealCLM_apply,
    innerSL_apply_apply,norm_smul,norm_neg,norm_mul,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le,Real.norm_eq_abs]
  norm_num

#print axioms phase_eq
#print axioms norm_phase
#print axioms shifted
#print axioms inverse
#print axioms norm_inverse
end Helmholtz.P1S4Centered
end
