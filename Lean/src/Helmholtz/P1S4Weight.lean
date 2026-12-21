import Helmholtz.P1S4Free
import Helmholtz.P1Quarter

/-! Lemma 4.2, C. The exact h^(-1) row cost of the free
resolvent in dimension two, including the full frequency tail. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap FourierTransform
open Helmholtz.Data Helmholtz.Interfaces
open scoped Real
namespace Helmholtz.P1S4Resolvent

def weight (C h : ℝ) (ξ : Plane) := (symbol C h ξ:ℂ)
def area (C : ℝ) := Real.sqrt (∫ ξ, ‖weight C 1 ξ‖^2)

variable {C h : ℝ}

theorem weight_cont (h : ℝ) (hc : 0 < C) : Continuous (weight C h) := by
  unfold weight symbol energy
  apply Complex.continuous_ofReal.comp
  apply Continuous.inv₀ (by fun_prop)
  intro ξ
  positivity

theorem weight_integrable (hc : 0 < C) : Integrable (fun ξ => ‖weight C 1 ξ‖^2) := by
  let a := min C ((2*π)^2)
  have ha : 0 < a := by unfold a; positivity
  have hi : Integrable (fun ξ : Plane => (1+‖ξ‖^2)^(-(4:ℝ)/2)) :=
    integrable_rpow_neg_one_add_norm_sq (by simp [Plane]; norm_num)
  refine (hi.const_mul (a⁻¹^2)).mono' ((weight_cont 1 hc).norm.pow 2).aestronglyMeasurable ?_
  filter_upwards with ξ
  rw [Real.norm_of_nonneg (sq_nonneg _),show -(4:ℝ)/2 = -(2:ℝ) by norm_num,
    Real.rpow_neg (by positivity),Real.rpow_two,← inv_pow,← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have he : a*(1+‖ξ‖^2) ≤ C + energy 1 ξ := by
    rw [mul_add,mul_one,energy,mul_one]
    exact add_le_add (min_le_left _ _)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  have hp : 0 < C + energy 1 ξ := by unfold energy; positivity
  rw [weight,Complex.norm_real,symbol,Real.norm_of_nonneg (by positivity),← mul_inv]
  exact (inv_le_inv₀ hp (by positivity)).mpr he

theorem scale (C h : ℝ) (ξ : Plane) : weight C h ξ = weight C 1 (h • ξ) := by
  simp only [weight,symbol,energy,mul_one,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring_nf

theorem weight_mem (hc : 0 < C) (hh : 0 < h) : MemLp (weight C h) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (weight_cont h hc).aestronglyMeasurable]
  exact ((weight_integrable hc).comp_smul hh.ne').congr
    (Eventually.of_forall fun ξ => by simp only [← scale])

theorem norm_weight (hc : 0 < C) (hh : 0 < h) :
    ‖(weight_mem hc hh).toLp (weight C h)‖ = area C / h := by
  have hnorm : ‖(weight_mem hc hh).toLp (weight C h)‖^2 = ∫ ξ, ‖weight C 1 (h • ξ)‖^2 := by
    rw [Helmholtz.Nontrapping.signal_energy]
    apply integral_congr_ae
    filter_upwards [(weight_mem hc hh).coeFn_toLp] with ξ hξ
    rw [hξ,scale]
  have hchange := Measure.integral_comp_smul_of_nonneg volume
    (fun ξ => ‖weight C 1 ξ‖^2) h (hR:=hh.le)
  simp only [Plane, finrank_euclideanSpace, Fintype.card_fin,smul_eq_mul] at hchange
  have hi : 0 ≤ ∫ ξ, ‖weight C 1 ξ‖^2 := integral_nonneg fun _ => sq_nonneg _
  apply (sq_eq_sq₀ (norm_nonneg _) (by unfold area; positivity)).mp
  rw [hnorm,hchange,area,div_pow,Real.sq_sqrt hi]
  field_simp

#print axioms weight_cont
#print axioms weight_integrable
#print axioms scale
#print axioms weight_mem
#print axioms norm_weight
end Helmholtz.P1S4Resolvent
end
