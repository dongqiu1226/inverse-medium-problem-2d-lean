import Helmholtz.P1S5RieszLift

/-!
Class C. Lemma 5.5, source/main.tex 1667–1678.
Undo the metric weight after spectral recovery. The lower estimate
uses the inhomogeneous order one-half multiplier already proved, so a
separate theorem on multiplication of distributions is not needed.
-/
noncomputable section
namespace Helmholtz.P1S5Gain
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S5Symbol
open Helmholtz.Interfaces.P1Positive Helmholtz.Interfaces.RayCompactness
open MeasureTheory Filter Metric
open scoped Topology
set_option maxHeartbeats 950000

variable {v w : Contrast} {n : Medium}

theorem down_le_half (v : Contrast) : ‖down v‖ ≤ ‖half v‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [down_energy v] with ξ hξ
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← hξ]
  exact le_mul_of_one_le_left (sq_nonneg _) (weight_one ξ)

theorem down_sub (v w : Contrast) : down (v-w) = down v - down w := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ w,down_addition,down_scale,neg_one_smul,sub_eq_add_neg]

theorem undo_exists (n : Medium) (hw : Supported w) :
    ∃ v, Supported v ∧ Scaled n v w := by
  have hc : Continuous (fourth n) := n.cont.sqrt.sqrt
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Plane) 1).exists_bound_of_continuousOn hc.continuousOn
  have hm : MemLp (fun x => fourth n x * w x) 2 volume := by
    refine ((Lp.memLp w).const_mul B).of_le
      (hc.aestronglyMeasurable.mul (Lp.stronglyMeasurable w).aestronglyMeasurable) ?_
    filter_upwards [hw] with x hx
    rcases lt_or_ge ‖x‖ 1 with h|h
    · rw [norm_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right ((hB x (by simpa [mem_closedBall] using h.le)).trans
        (le_abs_self _)) (norm_nonneg _)
    simp [hx h]
  refine ⟨hm.toLp _,?_,?_⟩
  · filter_upwards [hw,hm.coeFn_toLp] with x hx he
    intro h
    rw [he,hx h,mul_zero]
  filter_upwards [hm.coeFn_toLp] with x hx
  rw [hx,inv_mul_cancel_left₀ (fourth_pos n x).ne']

theorem symbol_exists (hn : ContDiff ℝ 4 n.n) : ∃ D : ℝ, 0 ≤ D ∧ Symbol (symbol n) D := by
  have hd : ContDiff ℝ 4 (symbol n) :=
    (Complex.ofRealCLM.contDiff.comp (fourth_smooth hn)).sub contDiff_const
  let I (j : ℕ) := ∫ y, ‖iteratedFDeriv ℝ j (symbol n) y‖
  have hp (j : ℕ) : 0 ≤ I j := integral_nonneg (fun _ => norm_nonneg _)
  exact ⟨∑ j ∈ Finset.range 5, I j, Finset.sum_nonneg (fun j _ => hp j),hd,symbol_compact n,
    fun j hj => Finset.single_le_sum (f:=I) (fun i _ => hp i) (Finset.mem_range.mpr (by omega))⟩

theorem inverse_estimate (hn : ContDiff ℝ 4 n.n) :
    ∃ C : ℝ, 0 < C ∧ ∀ v w : Contrast, ∀ u : State,
      Supported v → Scaled n v w → Spectral w u → ‖down v‖ ≤ C * ‖u‖ := by
  obtain ⟨D,hD,hs⟩ := symbol_exists hn
  have hp := cost_pos hD
  refine ⟨cost D+1,by positivity,?_⟩
  intro v w u hv hw hu
  have h := half_recover hv hw hD hs
  have hi : negativeHalf w ≤ ‖u‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [hu.energy_eq]
    exact riesz_lower _ (supported_riesz_integrable (hw.support hv))
  exact (down_le_half v).trans ((half_norm v).le.trans
    (h.trans (mul_le_mul_of_nonneg_left hi (by positivity))))

theorem undo_limit (hn : ContDiff ℝ 4 n.n) {a b : ℕ → Contrast} {u : ℕ → State}
    {U z : State} (ha : ∀ i, Supported (a i)) (hb : ∀ i, Scaled n (a i) (b i))
    (hu : ∀ i, Spectral (b i) (u i)) (hd : Tendsto (fun i => down (a i)) atTop (𝓝 z))
    (ht : Tendsto u atTop (𝓝 U)) (hv : Supported v) (hw : Scaled n v w) (he : Spectral w U) :
    down v = z := by
  obtain ⟨C,_,h⟩ := inverse_estimate hn
  apply tendsto_nhds_unique _ hd
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hh := (tendsto_iff_dist_tendsto_zero.mp ht).const_mul C
  rw [mul_zero] at hh
  refine squeeze_zero (fun _ => dist_nonneg) ?_ hh
  intro i
  rw [dist_eq_norm,dist_eq_norm,← down_sub]
  exact h _ _ _ (supported_sub (ha i) hv) ((hb i).sub hw) ((hu i).sub he)

#print axioms down_le_half
#print axioms down_sub
#print axioms undo_exists
#print axioms symbol_exists
#print axioms inverse_estimate
#print axioms undo_limit
end Helmholtz.P1S5Gain
end
