import Helmholtz.P1S4Energy

/-! Lemma 4.4, C. A uniform quadratic remainder for the
backward trajectory at an output phase point. Only a lower and
upper coefficient bound and a first derivative bound enter. -/
noncomputable section
open Set Filter Topology Helmholtz.Data Helmholtz.Interfaces
namespace Helmholtz.P1S4Energy

variable {a : Plane → ℝ} {z : Pair} {u : ℝ → Pair} {c D E R : ℝ}

theorem momentum_change (ha : Differentiable ℝ a) (hc : 0 < c)
    (hl : ∀ x, c ≤ a x) (hh : ∀ x, a x ≤ D)
    (hg : ∀ x, ‖fderiv ℝ a x‖ ≤ E)
    (hz : ‖z.2‖ ≤ R) (h : Trajectory a z u) (t : ℝ) :
    ‖(u t).2-z.2‖ ≤ ((Real.sqrt (R^2/c*D))^2/c^2 * E) * |t| := by
  let W := fun s => (‖(u s).2‖^2 / a (u s).1 ^ 2) • gradient a (u s).1
  have hW (s : ℝ) : ‖W s‖ ≤ (Real.sqrt (R^2/c*D))^2/c^2 * E := by
    have hp := hc.trans_le (hl (u s).1)
    unfold W
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    have he : ‖gradient a (u s).1‖ ≤ E := by
      unfold gradient
      rw [LinearIsometryEquiv.norm_map]
      exact hg _
    exact mul_le_mul (div_le_div₀ (sq_nonneg _)
      (pow_le_pow_left₀ (norm_nonneg _) (momentum ha hc hl hh hz h s) _)
      (by positivity) (pow_le_pow_left₀ hc.le (hl _) _)) he (norm_nonneg _) (by positivity)
  have H := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f':=W) (fun s _ => (components h s).2.hasDerivWithinAt) (fun s _ => hW s)
    (mem_univ 0) (mem_univ t)
  simpa only [h.1,sub_zero,Real.norm_eq_abs] using H

def cost (c D E R : ℝ) :=
  let P := Real.sqrt (R^2/c*D)
  2/c * (P^2/c^2*E) + 2*(E*(2/c*P))/c^2 * R

theorem velocity_change (ha : Differentiable ℝ a) (hc : 0 < c)
    (hl : ∀ x, c ≤ a x) (hh : ∀ x, a x ≤ D)
    (hE : 0 < E) (hg : ∀ x, ‖fderiv ℝ a x‖ ≤ E)
    (hz : ‖z.2‖ ≤ R) (h : Trajectory a z u) (t : ℝ) :
    ‖(2/a (u t).1) • (u t).2 - (2/a z.1) • z.2‖ ≤ cost c D E R * |t| := by
  have hp := hc.trans_le (hl (u t).1)
  have hq := hc.trans_le (hl z.1)
  let P := Real.sqrt (R^2/c*D)
  have hu := momentum_change ha hc hl hh hg hz h t
  have hv : |a z.1-a (u t).1| ≤ E * (2/c * P * |t|) := by
    rw [abs_sub_comm,← Real.norm_eq_abs]
    exact ((convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => ha x) (fun x _ => hg x) (mem_univ z.1) (mem_univ (u t).1)).trans
      (mul_le_mul_of_nonneg_left (spatial ha hc hl hh hz h t) hE.le)
  have hw : ‖2/a (u t).1-2/a z.1‖ ≤ 2*(E*(2/c*P*|t|))/c^2 := by
    rw [show 2/a (u t).1-2/a z.1 = 2*(a z.1-a (u t).1)/(a (u t).1 * a z.1) by
      field_simp,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_pos (by positivity : 0 < a (u t).1 * a z.1)]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hv (by positivity))
      (by positivity) (by rw [sq]; exact mul_le_mul (hl _) (hl _) hc.le hp.le)
  calc
    _ ≤ ‖(2/a (u t).1) • ((u t).2-z.2)‖ + ‖(2/a (u t).1-2/a z.1) • z.2‖ := by
      rw [smul_sub,sub_smul]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2/c * (P^2/c^2*E*|t|) + 2*(E*(2/c*P*|t|))/c^2 * R := by
      rw [norm_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2/a (u t).1)]
      exact add_le_add (mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hc (hl _))
        hu (norm_nonneg _) (by positivity)) (mul_le_mul hw hz (norm_nonneg _) (by positivity))
    _ = _ := by unfold cost P; ring

#print axioms momentum_change
#print axioms velocity_change
end Helmholtz.P1S4Energy
end
