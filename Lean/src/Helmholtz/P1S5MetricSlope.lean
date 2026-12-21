import Helmholtz.P1S5Slope
import Helmholtz.P1S5HalfUpper
import Helmholtz.P1S5Profile

/-!
Class C. Lemma 5.5, source/main.tex 1672–1678.
Control first differences after undoing the metric weight. All
derivatives of the multiplier are used only on a fixed compact disk.
-/
noncomputable section
namespace Helmholtz.P1S5Gain
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.P1S5Kernel Helmholtz.P1S5Symbol Helmholtz.P1S5Polar
open MeasureTheory Filter Metric
set_option maxHeartbeats 1200000

variable {n : Medium} {v w : Contrast} {t : ℝ}

theorem fourth_increment (hn : ContDiff ℝ 4 n.n) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ x, |fourth n x| ≤ B) ∧
      ∀ x : Plane, ‖x‖ ≤ 1 → ∀ j : Fin 2, ∀ t : ℝ, 0 < t → t ≤ 1 →
        |t⁻¹ * (fourth n (x+t • direction j)-fourth n x)| ≤ B := by
  have hc : ContDiff ℝ 2 (fourth n) := (fourth_smooth hn).of_le (by norm_num)
  obtain ⟨C,hC,h⟩ := compact_bound (isCompact_closedBall (0:Plane) 2)
    (fun _ _ => hc.contDiffAt)
  refine ⟨C+1,by positivity,?_,?_⟩
  · intro x
    by_cases hx : ‖x‖ ≤ 2
    · rw [← Real.norm_eq_abs]
      exact (h x (by simpa [mem_closedBall] using hx)).value.trans (by linarith)
    simp [fourth,n.exterior x (by linarith),hC]
  intro x hx j t ht ht'
  have hu (z : Plane) (hz : z ∈ closedBall x t) : z ∈ closedBall (0:Plane) 2 := by
    rw [mem_closedBall] at hz
    rw [mem_closedBall,dist_zero_right]
    linarith [dist_triangle z x 0,dist_zero_right z,dist_zero_right x]
  have hm := mean_step (g:=fourth n) (x:=x) ht j (fun z hz =>
    ⟨hc.differentiable (by norm_num) z,(h z (hu z hz)).first⟩)
  rw [abs_mul,abs_of_pos (inv_pos.mpr ht),← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hm (inv_pos.mpr ht).le).trans ?_
  rw [mul_comm C t,inv_mul_cancel_left₀ ht.ne']
  linarith

theorem Scaled.undo (hw : Scaled n v w) :
    ∀ᵐ x ∂volume, v x = fourth n x * w x := by
  filter_upwards [hw] with x hx
  rw [hx,mul_inv_cancel_left₀ (fourth_pos n x).ne']

theorem slope_product (hw : Scaled n v w) (j : Fin 2) (t : ℝ) :
    ∀ᵐ x ∂volume, slopeField j t v x = fourth n (x+t • direction j) * slopeField j t w x +
      t⁻¹ * (fourth n (x+t • direction j)-fourth n x) * w x := by
  have hp := (measurePreserving_add_right (volume : Measure Plane) (t • direction j)).quasiMeasurePreserving
  filter_upwards [slope_ae j v t,slope_ae j w t,hw.undo,hp.ae hw.undo] with x hv hc hx hy
  change v (x+t • direction j) = fourth n (x+t • direction j) * w (x+t • direction j) at hy
  rw [hv,hc,hx,hy]
  ring

theorem slope_pointwise (hn : ContDiff ℝ 4 n.n) (hv : Supported v) (hw : Scaled n v w) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j : Fin 2, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ᵐ x ∂volume, |slopeField j t v x| ≤ B * |slopeField j t w x| + B * |w x| := by
  obtain ⟨B,hB,hu,h⟩ := fourth_increment hn
  refine ⟨B,hB,?_⟩
  intro j t ht ht'
  filter_upwards [slope_product hw j t,hw.support hv] with x hx hy
  rw [hx]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hu _) (abs_nonneg _)
  rcases le_total ‖x‖ 1 with hz|hz
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (h x hz j t ht ht') (abs_nonneg _)
  simp [hy hz]

#print axioms fourth_increment
#print axioms Scaled.undo
#print axioms slope_product
#print axioms slope_pointwise
end Helmholtz.P1S5Gain
end
