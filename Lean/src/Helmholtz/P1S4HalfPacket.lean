import Helmholtz.P1S4HalfWeight

/-! Lemmas 4.2 and 4.4, C. Half-order variation of a free
resolvent packet in the h-scaled spatial variable. -/
noncomputable section
open Set Filter Topology MeasureTheory FourierTransform
open Helmholtz.Data Helmholtz.Interfaces
open scoped Real
namespace Helmholtz.P1S4Resolvent

variable {h C : ℝ}

def halfCost (C : ℝ) := Real.sqrt (4*π * ∫ ξ, halfWeight C ξ)

theorem half_packet (hc : 0 < C) (hh : 0 < h) {x y : Plane} {r : ℝ}
    (hr : 0 ≤ r) (hx : dist x y ≤ h*r^2) :
    ‖packet (weight_cont h hc) (weight_mem hc hh) x -
      packet (weight_cont h hc) (weight_mem hc hh) y‖ ≤ halfCost C * r / h := by
  let g := fun ξ => amplitude (weight C h) x ξ - amplitude (weight C h) y ξ
  have hi : Integrable (fun ξ => ‖g ξ‖^2) := by
    have hm : MemLp g 2 volume := (amp_mem (weight_cont h hc) (weight_mem hc hh) x).sub
      (amp_mem (weight_cont h hc) (weight_mem hc hh) y)
    exact hm.norm.integrable_sq
  have hj := ((half_integrable hc).comp_smul hh.ne').const_mul (4*π*r^2)
  have hpos : 0 ≤ ∫ ξ, halfWeight C ξ := integral_nonneg fun ξ => by unfold halfWeight; positivity
  apply (sq_le_sq₀ (norm_nonneg _) (by unfold halfCost; positivity)).mp
  rw [distance]
  refine (integral_mono hi hj (difference_amp hh hx)).trans_eq ?_
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume (halfWeight C) h
    (hR:=hh.le),finrank_euclideanSpace_fin,smul_eq_mul,halfCost,div_pow,mul_pow,
    Real.sq_sqrt (by positivity)]
  ring

#print axioms half_packet
end Helmholtz.P1S4Resolvent
end
