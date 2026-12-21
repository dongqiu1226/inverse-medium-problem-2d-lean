import CnCut
import Helmholtz.Data

/-!
Angular conventions for Lemmas 2.2–2.3 and Section 6.
The statement of circle_parseval is the expanded CircleParseval predicate.
It uses no regularity at the cut identifying the endpoint angles.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real ComplexConjugate
open Helmholtz.Radial.Circle Helmholtz.Direct.Cut
namespace Helmholtz.WFA2

theorem pair_arc : Helmholtz.Data.arcPair = ν.prod ν := by
  rw [Helmholtz.Data.arcPair, Helmholtz.Data.angles, Measure.volume_eq_prod,
    ← Measure.prod_restrict, restrict_Ico_eq_restrict_Ioc]
  rfl

theorem pair_error {p q : Helmholtz.Data.Pattern} {f g : ℝ × ℝ → ℂ}
    (hp : (fun x ↦ p x) =ᵐ[Helmholtz.Data.arcPair] f)
    (hq : (fun x ↦ q x) =ᵐ[Helmholtz.Data.arcPair] g) :
    ‖p-q‖ = Real.sqrt (∫ z, ‖f z-g z‖^2 ∂ν.prod ν) := by
  have h : ‖p-q‖^2 = ∫ z, ‖f z-g z‖^2 ∂ν.prod ν := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← pair_arc]
    apply integral_congr_ae
    filter_upwards [hp, hq, Lp.coeFn_sub p q] with z hx hy hz
    rw [real_inner_self_eq_norm_sq, hz, Pi.sub_apply, hx, hy]
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

theorem phase_fourier (j : ℤ) (x : ℝ) :
    fourier (-j) (x : AddCircle (2*π)) = conj (phase j x) := by
  rw [fourier_coe_apply, phase, ← Complex.exp_conj]
  congr 1
  push_cast
  simp only [map_mul, map_intCast, Complex.conj_ofReal, Complex.conj_I]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

theorem raw_eq (f : ℝ → ℂ) (j : ℤ) :
    (∫ θ, f θ * conj (phase j θ) ∂ν) =
      (2*π) • fourierCoeffOn (show 0 < 2*π by positivity) f j := by
  rw [fourierCoeffOn_eq_integral, sub_zero, one_div, smul_inv_smul₀ (by positivity),
    intervalIntegral.integral_of_le (by positivity), ν]
  apply integral_congr_ae
  filter_upwards with x
  rw [phase_fourier, smul_eq_mul, mul_comm]

theorem circle_parseval (f : ℝ → ℂ) (hf : Continuous f) :
    HasSum (fun j : ℤ ↦ ‖∫ θ, f θ * conj (phase j θ) ∂ν‖^2)
      ((2*π) * ∫ θ, ‖f θ‖^2 ∂ν) := by
  have ht : 0 < 2*π := by positivity
  have hm : MemLp f 2 ν :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
        ((hf.norm.pow 2).intervalIntegrable _ _))
  have h := (hasSum_sq_fourierCoeffOn ht hm).mul_left ((2*π)^2)
  rw [sub_zero, smul_eq_mul, intervalIntegral.integral_of_le ht.le, ← mul_assoc,
    sq, mul_assoc (2*π) (2*π), mul_inv_cancel₀ ht.ne', mul_one] at h
  simp_rw [raw_eq, norm_smul, Real.norm_of_nonneg ht.le, mul_pow (2*π), sq (2*π)]
  exact h

def arcSynthesis (V : Synthesis) : Synthesis := ((2*π:ℝ):ℂ) • V

theorem arc_synthesis {V : Synthesis} {u : Plane → ℝ → ℂ} (hv : Represents V u)
    (g : CircleL2) : ∀ᵐ x : Plane, arcSynthesis V g x = ∫ θ, u x θ * g θ ∂ν := by
  change ∀ᵐ x : Plane, (((2*π:ℝ):ℂ) • V g : Space) x = _
  filter_upwards [hv g, Lp.coeFn_smul ((2*π:ℝ):ℂ) (V g)] with x hx hy
  rw [hy, Pi.smul_apply, smul_eq_mul, hx, synthesisValue, mul_div_cancel₀]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

theorem generator_pair (k : ℝ) (V : Synthesis) (Q : Resolvent) (g f : CircleL2) :
    Complex.I*(k:ℂ)^2/(4*π) * inner ℂ (arcSynthesis V g) (Q (arcSynthesis V f)) =
      Complex.I*π*(k:ℂ)^2 * inner ℂ (V g) (Q (V f)) := by
  rw [arcSynthesis, smul_apply, smul_apply,
    map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring

#print axioms pair_arc
#print axioms pair_error
#print axioms phase_fourier
#print axioms raw_eq
#print axioms circle_parseval
#print axioms arc_synthesis
#print axioms generator_pair
end Helmholtz.WFA2
end
