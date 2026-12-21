import WFA2Fredholm
import WFA2Representatives

/-!
An L² kernel theorem is unnecessary here. The output has a continuous
representative on the closed disk for every input. Consequently pointwise
evaluation is bounded, and every weakly convergent sequence in the unit
ball is sent to a strongly convergent sequence by dominated convergence.
-/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
open Helmholtz.Direct.Cut
namespace Helmholtz.WFA2

theorem dominated_square {f : ℕ → Space} {b : Plane → ℝ}
    (hb : Integrable b)
    (h : ∀ n, ∀ᵐ x : Plane, ‖f n x‖^2 ≤ b x)
    (ht : ∀ᵐ x : Plane, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖f n‖) atTop (𝓝 0) := by
  have hi : Tendsto (fun n ↦ ∫ x, inner ℂ (f n x) (f n x)) atTop
      (𝓝 (∫ _ : Plane, (0 : ℂ))) := by
    apply tendsto_integral_of_dominated_convergence b _ hb
    · intro n
      filter_upwards [h n] with x hx
      simpa [inner_self_eq_norm_sq_to_K] using hx
    · filter_upwards [ht] with x hx
      simpa using hx.inner (𝕜 := ℂ) hx
    · intro n
      exact (Lp.aestronglyMeasurable (f n)).inner (Lp.aestronglyMeasurable (f n))
  simp_rw [← L2.inner_def, integral_zero] at hi
  simpa [Function.comp_def, inner_self_eq_norm_sq_to_K] using (Real.continuous_sqrt.tendsto _).comp hi.norm

theorem compact_cut {G : Resolvent} {S : ℝ} (hS : 0 < S)
    (hG : ∀ f, ∃ u : Plane → ℂ, Continuous u ∧
      ∀ᵐ x : Plane, G f x = (ball (0 : Plane) S).indicator u x) :
    IsCompactOperator G := by
  classical
  obtain ⟨V,hV⟩ := bounded_representatives hS hG
  let U := ball (0 : Plane) S
  have hrep (f : Space) : ∀ᵐ x : Plane,
      (∀ hx : x ∈ U, G f x = V f ⟨x,ball_subset_closedBall hx⟩) ∧
      (x ∉ U → G f x = 0) := by
    obtain ⟨u,_,hu⟩ := hG f
    filter_upwards [hV f,hu] with x hv hx
    exact ⟨hv,fun h ↦ hx.trans (indicator_of_notMem h _)⟩
  apply (isCompactOperator_iff_image_closedBall_subset_compact G.toLinearMap zero_lt_one).mpr
  refine ⟨G '' closedBall 0 1, isCompact_iff_isSeqCompact.mpr ?_, subset_rfl⟩
  intro a ha
  choose f hf he using ha
  obtain ⟨u,hu,φ,hφ,ht⟩ := weak_subsequence f (fun n ↦ mem_closedBall_zero_iff.mp (hf n))
  refine ⟨G u,⟨u,mem_closedBall_zero_iff.mpr hu,rfl⟩,φ,hφ,?_⟩
  have he' : a = G ∘ f := funext fun n ↦ (he n).symm
  rw [he',tendsto_iff_norm_sub_tendsto_zero]
  let b := U.indicator (fun _ ↦ (2*‖V‖)^2)
  have hb : Integrable b := by
    apply (integrable_indicator_iff isOpen_ball.measurableSet).mpr
    exact integrableOn_const (ne_of_lt measure_ball_lt_top)
  apply dominated_square hb
  · intro n
    filter_upwards [Lp.coeFn_sub (G (f (φ n))) (G u), hrep (f (φ n)), hrep u] with x hx hn hu'
    change ‖(G (f (φ n)) - G u) x‖^2 ≤ U.indicator _ x
    rw [hx, Pi.sub_apply]
    by_cases h : x ∈ U
    · rw [indicator_of_mem h,hn.1 h,hu'.1 h]
      have hB (v : Space) (hv : ‖v‖ ≤ 1) (y) : ‖V v y‖ ≤ ‖V‖ :=
        ((V v).norm_coe_le_norm y).trans ((V.le_opNorm v).trans
          (mul_le_of_le_one_right (norm_nonneg _) hv))
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [two_mul]
      exact (norm_sub_le _ _).trans (add_le_add
        (hB _ (mem_closedBall_zero_iff.mp (hf _)) _) (hB _ hu _))
    · rw [indicator_of_notMem h,hn.2 h,hu'.2 h]
      simp
  filter_upwards [ae_all_iff.mpr (fun n ↦ Lp.coeFn_sub (G (f (φ n))) (G u)),
    ae_all_iff.mpr (fun n ↦ hrep (f (φ n))), hrep u] with x hx hn hu'
  change Tendsto (fun n ↦ (G (f (φ n)) - G u) x) atTop (𝓝 0)
  simp_rw [hx, Pi.sub_apply]
  by_cases h : x ∈ U
  · simp_rw [fun n ↦ (hn n).1 h, hu'.1 h]
    let L := (ContinuousMap.evalCLM ℂ (⟨x, ball_subset_closedBall h⟩ :
      ↥(closedBall (0 : Plane) S))).comp V
    have hl := (ht L).sub_const (L u)
    rw [sub_self] at hl
    exact hl
  · simp_rw [fun n ↦ (hn n).2 h, hu'.2 h, sub_self]
    exact tendsto_const_nhds

#print axioms dominated_square
#print axioms compact_cut
end Helmholtz.WFA2
end

