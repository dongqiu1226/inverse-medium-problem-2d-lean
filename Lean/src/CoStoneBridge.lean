import CoRowPairing
import ScKernels

/- Paper 4.5, lines 1049–1057. Use the actual whole-line time
kernel of 4.3, with an open time buffer at ±T, and the bound of
4.4 at M=4. On the complement use 4.2 for all times. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ComplexConjugate
namespace Helmholtz.Paper.SmoothRows
open Helmholtz.Radial.Circle Helmholtz.Direct.Cut

open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (timeKernel)

abbrev Evol := ℝ → Plane → Plane → ℂ

theorem restricted_time {ω : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hω : ∀ t : ℝ, T ≤ |t| → ω t = 0)
    (h E : ℝ) (W : Evol) (x : Plane) :
    timeKernel h ω W E x x =
      kernelTimeIntegral h E T ω (fun t => W t x x) / ((2*Real.pi*h:ℝ):ℂ) := by
  let g := fun t => timeWeight h E ω t * W t x x
  have he : ∫ t, g t = ∫ t in -T..T, g t := by
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have hb : T ≤ |t| := le_of_not_gt (fun h => ht ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩)
    simp [g,timeWeight,hω t hb]
  change _ * (∫ t, g t) = (∫ t in -T..T, g t) / _
  rw [he,div_eq_mul_inv,mul_comm]

theorem cutoff_time {h E T F : ℝ} {ω χ : ℝ → ℝ} {S : ℂ} {W : Evol} {x : Plane}
    (hh : h ≤ 1) (ht : 0 ≤ T) (hf : 0 ≤ F)
    (hω : ∀ t : ℝ, T ≤ |t| → ω t = 0) (hχ : χ E = 1)
    (hstone : ‖(χ E:ℂ)*S - timeKernel h ω W E x x‖ ≤ F*h) :
    ∃ R : ℂ, S = kernelTimeIntegral h E T ω (fun t => W t x x) /
        ((2*Real.pi*h:ℝ):ℂ) + R ∧ ‖R‖ ≤ F := by
  refine ⟨S - timeKernel h ω W E x x,?_,?_⟩
  · rw [restricted_time ht hω]
    ring
  · rw [hχ,Complex.ofReal_one,one_mul] at hstone
    exact hstone.trans (mul_le_of_le_one_right hf hh)

def jointCap (C T : ℝ) := 1 + C + C*(1+T)^2

theorem joint_bounds {C T : ℝ} (hc : 0 ≤ C) :
    0 < jointCap C T ∧ C ≤ (jointCap C T)^2 ∧ C*(1+T)^2 ≤ jointCap C T := by
  have hh : 1+C ≤ jointCap C T := le_add_of_nonneg_right (by positivity)
  exact ⟨by linarith,by nlinarith [sq_nonneg (jointCap C T - 1)],
    le_add_of_nonneg_left (by positivity)⟩

theorem rapid4 {C h t T : ℝ} {x : Plane} {W : Evol}
    (hc : 0 ≤ C) (hh : 0 < h)
    (hs : ‖W t x x * W (-t) x x‖ ≤ C*h^(-4:ℝ)*(1+(|t|+‖x-x‖)/h)^(-4:ℝ)) :
    ‖W t x x * W (-t) x x‖ ≤ (jointCap C T)^2 *
      ((h⁻¹)^4 * ((1+|t|/h)^4)⁻¹) := by
  simp only [sub_self,norm_zero,add_zero,Real.rpow_neg hh.le,
    Real.rpow_neg (by positivity : 0 ≤ 1+|t|/h),Real.rpow_ofNat] at hs
  rw [inv_pow,← mul_assoc]
  exact hs.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (joint_bounds (T:=T) hc).2.1 (by positivity))
    (by positivity))

theorem separated_time {C T h : ℝ} (hc : 0 ≤ C) (ht : 0 ≤ T) (hs : h ≤ 1) :
    C*h ≤ jointCap C T / (1+T)^2 := by
  apply (mul_le_of_le_one_right hc hs).trans
  exact (le_div_iff₀ (by positivity)).mpr (joint_bounds hc).2.2

theorem all_time {C T h t : ℝ} (hc : 0 ≤ C) (ht : 0 ≤ T)
    (hh : 0 < h) (hs : h ≤ 1) (ht' : |t| ≤ T) :
    C*h ≤ jointCap C T * diagMass h t := by
  apply (separated_time hc ht hs).trans
  rw [diagMass,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_left (joint_bounds hc).1.le (by positivity)
    (pow_le_pow_left₀ (by positivity) (add_le_add hs ht') 2)

#print axioms restricted_time
#print axioms cutoff_time
#print axioms joint_bounds
#print axioms rapid4
#print axioms separated_time
#print axioms all_time
end Helmholtz.Paper.SmoothRows
end
