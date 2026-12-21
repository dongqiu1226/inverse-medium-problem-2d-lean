import ScLongPair
import EqualEnergyPlane

/-!
Lines 962–965 and 1007. Convert between the ordinary
angle, the homogeneous separation at long meetings and a
uniform lower bound for the Hamilton normal. No equality
of the two energies is used.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Concentration hiding Plane
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Nontrapping.EqualEnergy


def unitDir (p : Plane) : Plane := ‖p‖⁻¹ • p

theorem unit_dir {p : Plane} (hp : p ≠ 0) : ‖unitDir p‖ = 1 := by
  rw [unitDir,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)

theorem scaled_dir {p : Plane} (hp : p ≠ 0) : ‖p‖ • unitDir p = p :=
  smul_inv_smul₀ (norm_ne_zero_iff.mpr hp) p

theorem homogeneous_angle {p q : Plane} (hp : p ≠ 0) (hq : q ≠ 0) :
    angularDistance p q = ‖p‖*‖q‖*‖unitDir p + unitDir q‖ := by
  have he : (‖p‖*‖q‖) • (unitDir p + unitDir q) = ‖q‖ • p + ‖p‖ • q := by
    rw [smul_add,mul_smul,mul_smul,scaled_dir hq]
    rw [← mul_smul,mul_comm,mul_smul,scaled_dir hp]
  rw [angularDistance,← he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

theorem direction_from_meeting {p q : Plane} {d A : ℝ} (hd : 0 < d)
    (ha : ‖p‖ ≤ A) (hb : ‖q‖ ≤ A) (h : d ≤ angularDistance p q) :
    p ≠ 0 ∧ q ≠ 0 ∧ d/A^2 ≤ ‖unitDir p + unitDir q‖ := by
  have hu : 0 < angularDistance p q := hd.trans_le h
  have hp : p ≠ 0 := by intro he; simp [he,angularDistance] at hu
  have hq : q ≠ 0 := by intro he; simp [he,angularDistance] at hu
  have hA := (norm_pos_iff.mpr hp).trans_le ha
  rw [homogeneous_angle hp hq] at h
  refine ⟨hp,hq,(div_le_iff₀ (by positivity : 0 < A^2)).mpr ?_⟩
  rw [mul_comm,sq]
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul ha hb (norm_nonneg _) hA.le) (norm_nonneg _))

theorem unequal_lengths {p q : Plane} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (a b : ℝ) : ‖a • p + b • q‖^2 = (a-b)^2+a*b*‖p+q‖^2 := by
  rw [norm_add_sq_real,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
    norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,hp,hq,mul_one,mul_one,
    sq_abs,sq_abs]
  ring

theorem length_normal {p q : Plane} {a b A c : ℝ}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hA : 0 ≤ A) (ha : A ≤ a) (hb : A ≤ b)
    (hc : 0 < c) (h : c ≤ ‖p+q‖) : A*c ≤ ‖a • p + b • q‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,unequal_lengths hp hq]
  have hs : A^2 ≤ a*b := by
    rw [sq]
    exact mul_le_mul ha hb hA (hA.trans ha)
  exact (mul_le_mul hs (pow_le_pow_left₀ hc.le h 2) (sq_nonneg _)
    ((sq_nonneg _).trans hs)).trans (le_add_of_nonneg_left (sq_nonneg _))

theorem angle_to_normal {x y : Plane} {a b r C c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ C) (hb' : b ≤ C)
    (hr : 0 < r) (hx : r ≤ ‖x‖) (hy : r ≤ ‖y‖)
    (hc : 0 < c) (h : c ≤ ‖unitDir x + unitDir y‖) :
    (2*r/C)*c ≤ ‖hamNormal a b x y‖ := by
  have hp := norm_pos_iff.mp (hr.trans_le hx)
  have hq := norm_pos_iff.mp (hr.trans_le hy)
  have hC := ha.trans_le ha'
  have hl (u : ℝ) (hu : 0 < u) (hu' : u ≤ C) (v : Plane) (hv : r ≤ ‖v‖) :
      2*r/C ≤ (2/u)*‖v‖ := by
    rw [show 2*r/C = (2/C)*r by ring]
    exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hu hu') hv
      hr.le (by positivity)
  have hs := length_normal (unit_dir hp) (unit_dir hq) (by positivity : 0 ≤ 2*r/C)
    (hl a ha ha' x hx) (hl b hb hb' y hy) hc h
  rw [mul_smul,mul_smul,scaled_dir hp,scaled_dir hq] at hs
  exact hs

#print axioms unit_dir
#print axioms scaled_dir
#print axioms homogeneous_angle
#print axioms direction_from_meeting
#print axioms unequal_lengths
#print axioms length_normal
#print axioms angle_to_normal

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
