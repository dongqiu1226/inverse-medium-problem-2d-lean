import Helmholtz.Concentration

/-!
Lemma 5.2, lines 1529–1530. Classification C.
An outward straight leg enters the exterior from some point of a
smaller disk. Orthogonal projection bounds its radial component.
-/

noncomputable section
namespace Helmholtz.Paper.WKB
open Helmholtz.Concentration MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

variable {z w U V : Plane} {B t : ℝ}

theorem transverse_square (z U : Plane) (hU : ‖U‖ = 1) (t : ℝ) :
    ‖z - t • U‖^2 = ‖z‖^2 - (inner ℝ z U)^2 + (t-inner ℝ z U)^2 := by
  have hcross : inner ℝ U z = inner ℝ z U := by rw [real_inner_comm]
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq,hcross,norm_smul,hU,
    Real.norm_eq_abs,mul_one,sq_abs]
  ring

theorem radial_projection (hB : 0 ≤ B) (hz : B < ‖z‖) (hw : ‖w‖ ≤ B)
    (hU : ‖U‖ = 1) (ht : 0 < t) (he : z = w + t • U) :
    Real.sqrt (‖z‖^2-B^2) ≤ inner ℝ z U := by
  have hf : z-t • U = w := sub_eq_iff_eq_add.mpr he
  have h₁ := transverse_square z U hU t
  rw [hf] at h₁
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) hw 2
  have h₃ : B^2 < ‖z‖^2 := by nlinarith
  have h₄ : 0 ≤ inner ℝ z U := by
    by_contra! hn
    nlinarith only [h₁,h₂,h₃,sq_nonneg t,mul_neg_of_pos_of_neg ht hn]
  exact (Real.sqrt_le_iff).mpr ⟨h₄,by
    nlinarith only [h₁,h₂,sq_nonneg (t-inner ℝ z U)]⟩

theorem angle_norm (hU : ‖U‖ = 1) (hV : ‖V‖ = 1) :
    ‖U+V‖^2 = 2 * inner ℝ U (U+V) := by
  have hcross : inner ℝ V U = inner ℝ U V := by rw [real_inner_comm]
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left,inner_add_right,hcross,
    real_inner_self_eq_norm_sq,hU,hV]
  ring

theorem angle_projection (hB : 0 ≤ B) (hz : B < ‖z‖)
    (hU : ‖U‖ = 1) (hV : ‖V‖ = 1)
    (hu : Real.sqrt (‖z‖^2-B^2) ≤ inner ℝ z U)
    (hv : Real.sqrt (‖z‖^2-B^2) ≤ inner ℝ z V) :
    2*(‖z‖^2-B^2) ≤ ‖z‖^2 * inner ℝ U (U+V) := by
  have hh : 2*Real.sqrt (‖z‖^2-B^2) ≤ ‖z‖*‖U+V‖ := by
    apply le_trans _ ((le_abs_self _).trans (abs_real_inner_le_norm z (U+V)))
    rw [inner_add_right,two_mul]
    exact add_le_add hu hv
  have ht := pow_le_pow_left₀ (by positivity) hh 2
  rw [mul_pow,mul_pow,angle_norm hU hV,Real.sq_sqrt (by nlinarith)] at ht
  linarith only [ht]

#print axioms transverse_square
#print axioms radial_projection
#print axioms angle_norm
#print axioms angle_projection
end Helmholtz.Paper.WKB
end
