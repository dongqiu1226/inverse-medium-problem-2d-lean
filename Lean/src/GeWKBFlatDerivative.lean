import GeWKBHankelModel

/-!
Lemma 5.2, line 1526. Classification C.
Differentiating the two-term flat approximation leaves exactly one
explicit coefficient of size k⁻¹.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

open Helmholtz.Simple Helmholtz.Simple.OpticalWKB

variable {k r : ℝ}

theorem flatPhase_deriv (k r : ℝ) :
    HasDerivAt (flatPhase k) (flatPhase k r * freq k) r := by
  have hh : flatPhase k = fun t ↦ carrier k t * PhaseLift.wave (π/4) :=
    funext (fun t ↦ wave_additive _ _)
  rw [hh]
  refine ((carrier_deriv k r).mul_const (PhaseLift.wave (π/4))).congr_deriv ?_
  ring

theorem flatPrincipal_deriv (hr : 0 < r) :
    HasDerivAt flatPrincipal (-(1/2:ℝ)*r⁻¹*flatPrincipal r) r := by
  refine ((weight_deriv hr).const_mul factor).congr_deriv ?_
  unfold flatPrincipal
  ring

theorem flatSecondary_deriv (hr : 0 < r) :
    HasDerivAt flatSecondary (-(3/2:ℝ)*r⁻¹*flatSecondary r) r := by
  refine ((correction_deriv hr).const_mul (-factor)).congr_deriv ?_
  unfold flatSecondary
  ring

def flatTail (k r : ℝ) :=
  flatPhase k r * (flatPrincipal r:ℂ) * (3*Complex.I/(16*(k:ℂ)*(r:ℂ)^2))

theorem flatRay_deriv (hk : 0 < k) (hr : 0 < r) :
    HasDerivAt (flatRay k) (derivativeModel k r + flatTail k r) r := by
  have h₁ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (flatPrincipal_deriv hr)
  have h₂ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (flatSecondary_deriv hr)
  have hh := (flatPhase_deriv k r).mul (h₁.add (h₂.div_const (Complex.I*(k:ℂ))))
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hi := Complex.I_ne_zero
  refine hh.congr_deriv ?_
  simp only [Pi.add_apply,Pi.mul_apply,Complex.ofRealCLM_apply,Function.comp_apply,flat_ratio hr,
    derivativeModel,flatTail,freq]
  push_cast
  field_simp
  ring_nf
  <;> simp only [Complex.I_sq]
  <;> ring

theorem flatTail_norm (hk : 0 < k) (hr : 0 < r) :
    ‖flatTail k r‖ = flatPrincipal r * (3/(16*k*r^2)) := by
  have hp : 0 < flatPrincipal r := by rw [flat_principal_eq hr]; positivity
  simp only [flatTail,flatPhase,norm_mul,norm_div,norm_pow,PhaseLift.wave_norm,one_mul,
    Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
    abs_of_pos hk,abs_of_pos hr]
  norm_num

#print axioms flatPhase_deriv
#print axioms flatPrincipal_deriv
#print axioms flatSecondary_deriv
#print axioms flatRay_deriv
#print axioms flatTail_norm
end Helmholtz.Paper.WKB
end
