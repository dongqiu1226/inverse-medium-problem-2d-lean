import ScRowGram
import CoLeftRows
import CoRowPairing

/-!
Lemma 4.6, lines 1072–1083. The circle measure ν is dθ.
Multiplication by (2π)⁻¹ identifies the two normalized angular
variables with a vector in L²(ν × ν). The rows r and s from
anglesOf are already conjugated.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open ContinuousLinearMap

local instance scNuFinite : IsFiniteMeasure ν :=
  ⟨by rw [ν,Measure.restrict_apply_univ,Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩

abbrev TwoAngles := Lp ℂ 2 (ν.prod ν)

def tensorFunction (r s : CircleL2) (z : ℝ × ℝ) := r z.1 * s z.2

theorem tensor_mem (r s : CircleL2) : MemLp (tensorFunction r s) 2 (ν.prod ν) := by
  have hm : Measurable (tensorFunction r s) :=
    ((Lp.stronglyMeasurable r).measurable.comp measurable_fst).mul
      ((Lp.stronglyMeasurable s).measurable.comp measurable_snd)
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  simp only [tensorFunction,norm_mul,mul_pow]
  exact ((Lp.memLp r).norm.integrable_sq).mul_prod ((Lp.memLp s).norm.integrable_sq)

def tensorVector (r s : CircleL2) : TwoAngles :=
  (tensor_mem r s).toLp (tensorFunction r s)

theorem tensor_values (r s : CircleL2) :
    (tensorVector r s : (ℝ × ℝ) → ℂ) =ᵐ[ν.prod ν] tensorFunction r s :=
  (tensor_mem r s).coeFn_toLp

theorem tensor_inner (r s u v : CircleL2) :
    inner ℂ (tensorVector r s) (tensorVector u v) = inner ℂ r u * inner ℂ s v := by
  let f := fun θ ↦ inner ℂ (r θ) (u θ)
  let g := fun θ ↦ inner ℂ (s θ) (v θ)
  have hi : Integrable (fun z : ℝ × ℝ ↦ f z.1 * g z.2) (ν.prod ν) :=
    (L2.integrable_inner (𝕜 := ℂ) r u).mul_prod (L2.integrable_inner (𝕜 := ℂ) s v)
  have he : (fun z ↦ inner ℂ (tensorVector r s z) (tensorVector u v z)) =ᵐ[ν.prod ν]
      fun z ↦ f z.1 * g z.2 := by
    filter_upwards [tensor_values r s,tensor_values u v] with z h h'
    rw [h,h']
    change u z.1 * v z.2 * conj (r z.1 * s z.2) =
      u z.1 * conj (r z.1) * (v z.2 * conj (s z.2))
    rw [map_mul]
    ring
  rw [L2.inner_def,integral_congr_ae he,integral_prod _ hi]
  simp only [integral_const_mul,integral_mul_const]
  simp only [L2.inner_def,f,g]

theorem tensor_norm (r s : CircleL2) : ‖tensorVector r s‖ = ‖r‖*‖s‖ := by
  have h := congrArg norm (tensor_inner r s r s)
  simp only [norm_mul, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, Real.norm_eq_abs, abs_norm] at h
  rw [← mul_pow] at h
  exact le_antisymm (le_of_sq_le_sq h.le (by positivity))
    (le_of_sq_le_sq h.ge (norm_nonneg _))


def angularPair (r s : CircleL2) : TwoAngles :=
  (((2*Real.pi:ℝ):ℂ)⁻¹) • tensorVector r s

theorem angular_pair_inner (r s u v : CircleL2) :
    inner ℂ (angularPair r s) (angularPair u v) = gram r u * gram s v := by
  rw [angularPair,angularPair,inner_smul_left,inner_smul_right,tensor_inner]
  unfold gram
  rw [map_inv₀,Complex.conj_ofReal]
  ring

theorem angular_pair_norm (r s : CircleL2) :
    ‖angularPair r s‖ = (2*Real.pi)⁻¹ * (‖r‖*‖s‖) := by
  rw [angularPair,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity),tensor_norm]

theorem pair_difference (r s u v : CircleL2) :
    tensorVector r s - tensorVector u v =
      tensorVector (r-u) s + tensorVector u (s-v) := by
  have h (a b : CircleL2) :
      inner ℂ (tensorVector a b) (tensorVector r s - tensorVector u v -
        (tensorVector (r-u) s + tensorVector u (s-v))) = 0 := by
    simp only [inner_sub_right,inner_add_right,tensor_inner]
    ring
  apply sub_eq_zero.mp
  refine (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
  rw [inner_sub_left,inner_sub_left,inner_add_left,h,h,h,h]
  simp

theorem pair_distance (r s u v : CircleL2) :
    ‖tensorVector r s - tensorVector u v‖ ≤ ‖r-u‖*‖s‖ + ‖u‖*‖s-v‖ := by
  rw [pair_difference]
  exact (norm_add_le _ _).trans_eq (by rw [tensor_norm,tensor_norm])

#print axioms tensor_mem
#print axioms tensor_values
#print axioms tensor_inner
#print axioms tensor_norm
#print axioms angular_pair_inner
#print axioms angular_pair_norm
#print axioms pair_difference
#print axioms pair_distance

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
