import Helmholtz.P1S4Mean

/-! Lemma 4.2, C. A quantitative approximation of the continuous
kernel by a pair of L² tests. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric Helmholtz.Data Helmholtz.Interfaces
namespace Helmholtz.P1S4Mean

variable {A : Op} {W : Pair → ℂ} {x y : Plane} {r D L : ℝ}

theorem deviation {f : Plane → ℂ} {c : ℂ} (hr : 0 < r)
    (hi : IntegrableOn f (closedBall x r))
    (hd : ∀ᵐ u ∂volume.restrict (closedBall x r), ‖c - f u‖ ≤ D) :
    ‖area r • c - ∫ u in closedBall x r, f u‖ ≤ D * area r := by
  have hi' : Integrable (fun _ => c) (volume.restrict (closedBall x r)) :=
    integrableOn_const (isCompact_closedBall x r).measure_lt_top.ne
  change Integrable f (volume.restrict (closedBall x r)) at hi
  rw [← volume_eq x hr,← setIntegral_const,← integral_sub hi' hi]
  exact norm_setIntegral_le_of_norm_le_const_ae (isCompact_closedBall x r).measure_lt_top hd

theorem variation (hc : Continuous W) (hW : Represents A W) (hr : 0 < r)
    (hv : ∀ u ∈ closedBall x r, ∀ v ∈ closedBall y r, ‖W (x,y) - W (u,v)‖ ≤ D) :
    ‖(area r)^2 • W (x,y) - pair A x y r‖ ≤ D * (area r)^2 := by
  rw [sq,mul_smul,pair_eq,← mul_assoc]
  apply deviation hr (((Lp.memLp (A (test y r))).locallyIntegrable (by norm_num)).integrableOn_isCompact
    (isCompact_closedBall x r))
  filter_upwards [ae_restrict_mem measurableSet_closedBall,
    ae_restrict_of_ae (ball_integral hW y r)] with u hu h
  rw [h]
  have hf : Continuous (fun v => W (u,v)) := hc.comp (continuous_const.prodMk continuous_id)
  apply deviation hr (hf.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall _ _))
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with v hv'
  exact hv _ hu _ hv'

theorem point (hc : Continuous W) (hW : Represents A W) (hr : 0 < r)
    (hv : ∀ u ∈ closedBall x r, ∀ v ∈ closedBall y r, ‖W (x,y) - W (u,v)‖ ≤ D)
    (hb : ‖pair A x y r‖ ≤ L * (area r)^2) :
    ‖W (x,y)‖ ≤ D + L := by
  have ha := area_pos hr
  have h₁ := norm_le_norm_sub_add (area r ^ 2 • W (x,y)) (pair A x y r)
  rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _),mul_comm] at h₁
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos ha)
  exact h₁.trans ((add_le_add (variation hc hW hr hv) hb).trans_eq (add_mul _ _ _).symm)

theorem limit (hc : Continuous W) (hW : Represents A W)
    (hb : ∀ᶠ r in 𝓝[>] (0:ℝ), ‖pair A x y r‖ ≤ L * (area r)^2) :
    ‖W (x,y)‖ ≤ L := by
  by_contra! h
  let D := (‖W (x,y)‖-L)/2
  have hd : 0 < D := by unfold D; linarith
  obtain ⟨δ,hδ,h₁⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x:=(x,y))) D hd
  have h₂ : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r < δ :=
    (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hδ))
  obtain ⟨r,⟨hr,hr'⟩,h₃⟩ := (h₂.and hb).exists
  have h₄ : ‖W (x,y)‖ ≤ D+L := by
    refine point hc hW hr ?_ h₃
    intro u hu v hv
    rw [← dist_eq_norm,dist_comm]
    apply le_of_lt (h₁ (x:=(u,v)) ?_)
    rw [Prod.dist_eq]
    exact max_lt ((mem_closedBall.mp hu).trans_lt hr') ((mem_closedBall.mp hv).trans_lt hr')
  unfold D at h₄
  linarith

#print axioms deviation
#print axioms variation
#print axioms point
#print axioms limit
end Helmholtz.P1S4Mean
end
