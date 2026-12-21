import WFA1Amplitude
import WFA1Laplace

/-! Plane wave differentiation on the actual plane. -/
noncomputable section
open Set Filter Topology MeasureTheory FourierTransform ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Resolvent
open scoped Real LineDeriv SchwartzMap ContDiff
namespace Helmholtz.WFA1

def modulation (ξ : Plane) (h : ℝ) : Plane →L[ℝ] ℂ :=
  (Complex.I / (h:ℂ)) • (Complex.ofRealCLM ∘L innerSL ℝ ξ)

def wave (ξ : Plane) (h : ℝ) (y : Plane) := Complex.exp (modulation ξ h y)

theorem wave_diff (ξ v : Plane) (h : ℝ) {f : Amp} (hf : Differentiable ℝ f) :
    direction v (wave ξ h * f) =
      wave ξ h * (modulation ξ h v • f + direction v f) := by
  funext y
  have he : HasFDerivAt (wave ξ h) (wave ξ h y • modulation ξ h) y :=
    (modulation ξ h).hasFDerivAt.cexp
  have hd := (he.mul (hf y).hasFDerivAt).fderiv
  rw [direction,hd]
  simp only [direction,add_apply,smul_apply,smul_eq_mul,Pi.mul_apply,Pi.add_apply,Pi.smul_apply]
  ring

theorem wave_diff₂ (ξ v : Plane) (h : ℝ) {f : Amp} (hf : ContDiff ℝ ∞ f) (y : Plane) :
    direction v (direction v (wave ξ h * f)) y = wave ξ h y *
      ((modulation ξ h v)^2 * f y + 2 * modulation ξ h v * direction v f y +
        direction v (direction v f) y) := by
  have hd : ContDiff ℝ ∞ (direction v f) :=
    (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  have hs : ContDiff ℝ ∞ (modulation ξ h v • f + direction v f) :=
    (hf.const_smul (modulation ξ h v)).add hd
  rw [wave_diff ξ v h (hf.differentiable (by simp)),wave_diff ξ v h (hs.differentiable (by simp))]
  have he := (((hf.differentiable (by simp) y).hasFDerivAt.const_smul (modulation ξ h v)).add
    (hd.differentiable (by simp) y).hasFDerivAt).fderiv
  have he' : fderiv ℝ (modulation ξ h v • f + direction v f) y =
      modulation ξ h v • fderiv ℝ f y + fderiv ℝ (direction v f) y := he
  simp only [direction,he',Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_apply,smul_apply]
  ring

theorem wave_lap {ξ u v : Plane} {h : ℝ} (hh : 0 < h)
    (hj : ξ = (inner ℝ ξ u) • u + (inner ℝ ξ v) • v)
    (he : ‖ξ‖^2 = inner ℝ ξ u ^ 2 + inner ℝ ξ v ^ 2)
    {f : Amp} (hf : ContDiff ℝ ∞ f) (y : Plane) :
    (-(h:ℂ)^2) * trace₂ u v (wave ξ h * f) y =
      wave ξ h y * ((‖ξ‖:ℂ)^2 * f y + lower h u v ξ f y) := by
  have hs : direction ξ f y = (inner ℝ ξ u : ℂ) * direction u f y +
      (inner ℝ ξ v : ℂ) * direction v f y := by
    unfold direction
    conv => lhs; rw [hj]
    rw [map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul]
  have hn : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hu : (‖ξ‖:ℂ)^2 = (inner ℝ ξ u:ℂ)^2 + (inner ℝ ξ v:ℂ)^2 := by exact_mod_cast he
  simp only [trace₂,Pi.add_apply,wave_diff₂ ξ u h hf,wave_diff₂ ξ v h hf,
    lower,Pi.smul_apply,smul_eq_mul,hs,hu,modulation,smul_apply,comp_apply,
    Complex.ofRealCLM_apply,innerSL_apply_apply]
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

#print axioms wave_diff
#print axioms wave_diff₂
#print axioms wave_lap
end Helmholtz.WFA1
end
