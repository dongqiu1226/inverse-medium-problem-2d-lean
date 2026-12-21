import Helmholtz.P1S4Variation

/-! Lemma 4.2, C. Uniformly bounded and Lipschitz normalized
operator samples pass to the continuous kernel. -/
noncomputable section
open Set Filter Topology Metric Helmholtz.Data Helmholtz.Interfaces
namespace Helmholtz.P1S4Mean

def sample (A : Op) (p : Pair) (r : ℝ) := ((area r)^2)⁻¹ • pair A p.1 p.2 r

theorem sample_limit {A : Op} {W : Pair → ℂ} (hc : Continuous W) (hW : Represents A W)
    (p : Pair) : Tendsto (sample A p) (𝓝[>] (0:ℝ)) (𝓝 (W p)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,h₁⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x:=p)) (ε/2) (by positivity)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)]
    with r hr h₂
  have hp : 0 < r := hr
  have hr' : r < δ := h₂
  have ha := area_pos hp
  have he : ‖(area r)^2 • W p - pair A p.1 p.2 r‖ ≤ (ε/2) * (area r)^2 := by
    refine variation hc hW hp ?_
    intro u hu v hv
    rw [← dist_eq_norm,dist_comm]
    apply le_of_lt (h₁ (x:=(u,v)) ?_)
    rw [Prod.dist_eq]
    exact max_lt ((mem_closedBall.mp hu).trans_lt hr') ((mem_closedBall.mp hv).trans_lt hr')
  rw [dist_comm,dist_eq_norm]
  have heq : W p - sample A p r =
      ((area r)^2)⁻¹ • ((area r)^2 • W p - pair A p.1 p.2 r) := by
    rw [smul_sub,inv_smul_smul₀ (by positivity : (area r)^2 ≠ 0)]
    rfl
  rw [heq,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_lt (by
    field_simp
    linarith)

theorem sample_bound {A : Op} {p : Pair} {C r : ℝ} (hr : 0 < r)
    (h : ‖pair A p.1 p.2 r‖ ≤ C*(area r)^2) :
    ‖sample A p r‖ ≤ C := by
  have ha := area_pos hr
  rw [sample,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by field_simp)

theorem sample_diff {A : Op} {p q : Pair} {C r : ℝ} (hr : 0 < r)
    (h : ‖pair A p.1 p.2 r - pair A q.1 q.2 r‖ ≤ C*(area r)^2) :
    ‖sample A p r - sample A q r‖ ≤ C := by
  have ha := area_pos hr
  rw [sample,sample,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by field_simp)

#print axioms sample_limit
#print axioms sample_bound
#print axioms sample_diff
end Helmholtz.P1S4Mean
end
