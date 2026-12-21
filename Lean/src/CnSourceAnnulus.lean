import CnAnnulusError

/-!
Lemma 3.2. A single measurable angle on the source plane, with no choice of
an angle for the target x. Values of the source radius off its support are
clamped so all Hankel arguments in the auxiliary integrals stay away from zero.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ContDiff ComplexConjugate
open Helmholtz.Radial Helmholtz.Radial.Circle
open Helmholtz.Direct.Cut Helmholtz.Direct.Acoustic
open Helmholtz.Optimality.AngularParity (turn)
open Helmholtz.Optimality.AngularParity.Disk (axis projection)
namespace Helmholtz.Direct.Comparison

open Helmholtz.Optimality.AngularParity.Disk (pointKernel cylindrical signedFactor)
open Helmholtz.Optimality.AngularParity.Disk.Wide
open Helmholtz.Radial.SignedGraf (band in_band band_step cost sourceMode weighted moments density)


def radius (y : Plane) := max 4 (min 5 ‖y‖)
def bearing (y : Plane) :=
  if y 1 < 0 then -Real.arccos (y 0/‖y‖) else Real.arccos (y 0/‖y‖)

def Annular (S : Field) := ∀ y, S y ≠ 0 → 4 ≤ ‖y‖ ∧ ‖y‖ ≤ 5
def amplitude (S : Field) (y : Plane) := Complex.I/4 * S y
def trial (H : Profile) (k : ℝ) (S : Field) (N : ℕ) :=
  density volume H k radius bearing (amplitude S) N

def freeKernel (H : Profile) (k : ℝ) (x y : Plane) :=
  Complex.I/4 * H 0 (k*‖y-x‖)

def freeField (H : Profile) (k : ℝ) (S : Field) (x : Plane) :=
  ∫ y, freeKernel H k x y*S y

theorem radius_cont : Continuous radius := by unfold radius; fun_prop
theorem radius_min (y : Plane) : 4 ≤ radius y := le_max_left _ _
theorem radius_max (y : Plane) : radius y ≤ 5 :=
  max_le (by norm_num) (min_le_left _ _)
theorem bearing_meas : Measurable bearing := by
  unfold bearing
  apply Measurable.ite
  · exact measurableSet_lt (by fun_prop) measurable_const
  · exact (Real.continuous_arccos.measurable.comp (by fun_prop)).neg
  · exact Real.continuous_arccos.measurable.comp (by fun_prop)

theorem polar_sq (y : Plane) : ‖y‖^2 = y 0^2+y 1^2 := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply,Fin.sum_univ_two]
  simp [Real.inner_apply,pow_two]

theorem polar_identity {y : Plane} (hy : 0 < ‖y‖) : ‖y‖ • axis (bearing y) = y := by
  have hb : |y 0| ≤ ‖y‖ := by
    nlinarith [sq_abs (y 0),abs_nonneg (y 0),sq_nonneg (y 1),polar_sq y]
  have h₀ : -1 ≤ y 0/‖y‖ := (le_div_iff₀ hy).mpr (by linarith [(abs_le.mp hb).1])
  have h₁ : y 0/‖y‖ ≤ 1 := (div_le_iff₀ hy).mpr (by linarith [(abs_le.mp hb).2])
  have he : 1-(y 0/‖y‖)^2 = (y 1/‖y‖)^2 := by
    field_simp
    nlinarith [polar_sq y]
  have hs : Real.sin (Real.arccos (y 0/‖y‖)) = |y 1|/‖y‖ := by
    rw [Real.sin_arccos,he,Real.sqrt_sq_eq_abs,abs_div,abs_of_pos hy]
  have hc := Real.cos_arccos h₀ h₁
  ext i
  fin_cases i
  · simp only [axis,PiLp.smul_apply,smul_eq_mul,bearing]
    split_ifs <;> simp [hc] <;> field_simp
  · simp only [axis,PiLp.smul_apply,smul_eq_mul,bearing]
    split_ifs with h
    · simp [hs,abs_of_neg h]
      <;> field_simp <;> ring
    · simp [hs,abs_of_nonneg (le_of_not_gt h)]
      <;> field_simp

theorem annular_identity {S : Field} (hS : Annular S) (H : Profile) (k : ℝ)
    (x y : Plane) :
    freeKernel H k x y*S y = pointKernel H k (radius y) (bearing y) x*S y := by
  by_cases hz : S y = 0
  · rw [hz,mul_zero,mul_zero]
  obtain ⟨hm,hM⟩ := hS y hz
  have he : radius y = ‖y‖ := by rw [radius,min_eq_right hM,max_eq_right hm]
  rw [he,pointKernel,Helmholtz.Optimality.AngularParity.Disk.gap,
    polar_identity (show 0 < ‖y‖ by linarith)]
  rfl

theorem amplitude_int {S : Field} (hi : Integrable S) : Integrable (amplitude S) :=
  hi.const_mul _

theorem amplitude_mass {S : Field} (hi : Integrable S) :
    (∫ y, ‖amplitude S y‖) ≤ ∫ y, ‖S y‖ := by
  refine integral_mono (amplitude_int hi).norm hi.norm (fun y ↦ ?_)
  simp only [amplitude,norm_mul,norm_div,Complex.norm_I]
  have ht : ‖(4:ℂ)‖ = 4 := by norm_num
  rw [ht]
  linarith [norm_nonneg (S y)]

#print axioms radius_cont
#print axioms radius_min
#print axioms radius_max
#print axioms bearing_meas
#print axioms polar_sq
#print axioms polar_identity
#print axioms annular_identity
#print axioms amplitude_int
#print axioms amplitude_mass

end Helmholtz.Direct.Comparison
end
