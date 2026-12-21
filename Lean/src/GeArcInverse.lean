import GeArcChart

/-!
Lemma 5.6, lines 1780–1791. Classification C.
Invert the slope quotient on a deleted neighborhood. This proof uses
only two continuous derivatives of the phase.
-/

noncomputable section
namespace Helmholtz.Simple.FiniteMorse.RealArc
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

variable {R α β b x : ℝ}

theorem Morse.beta_pos (p : Morse R α β) (ha : 0 < α) (hx : x ∈ win R α) :
    0 < β := by
  have h := p.pinched _ (p.at_inv ha hx).1
  exact ha.trans_le (h.1.trans h.2)

theorem Morse.inv_cont (p : Morse R α β) (ha : 0 < α) (hx : x ∈ win R α) :
    ContinuousAt p.inv x := by
  have hh := div_pos ha (Real.sqrt_pos.mpr (p.beta_pos ha hx))
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp ((window_open R α).mem_nhds hx)
  refine ⟨min δ (α / Real.sqrt β * ε),lt_min hδ (mul_pos hh hε),?_⟩
  intro y hy
  have ht := lt_min_iff.mp hy
  have hy' : y ∈ win R α := hsub (mem_ball.mpr ht.1)
  rw [Real.dist_eq]
  apply lt_of_mul_lt_mul_left _ hh.le
  exact (p.separation ha hx hy').trans_lt (by rw [← Real.dist_eq]; exact ht.2)

theorem Morse.inv_deleted (p : Morse R α β) (ha : 0 < α) (hx : x ∈ win R α) :
    Tendsto p.inv (𝓝[≠] x) (𝓝[≠] (p.inv x)) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨(p.inv_cont ha hx).tendsto.mono_left nhdsWithin_le_nhds,?_⟩
  have hh : ∀ᶠ y in 𝓝[≠] x, y ∈ win R α :=
    mem_nhdsWithin_of_mem_nhds ((window_open R α).mem_nhds hx)
  have hn : ∀ᶠ y in 𝓝[≠] x, y ≠ x := self_mem_nhdsWithin
  filter_upwards [hh,hn] with y hy hn'
  intro he
  exact hn' ((p.at_inv ha hy).2.symm.trans
    ((congrArg (chart p.h) he).trans (p.at_inv ha hx).2))

theorem Morse.jac_factors (p : Morse R α β) (ha : 0 < α) (hx : x ∈ win R α) :
    α ≤ mean p.h (p.inv x) ∧ mean p.h (p.inv x) ≤ β ∧
    α ≤ Q p.h (p.inv x) ∧ Q p.h (p.inv x) ≤ β := by
  have ht := (p.at_inv ha hx).1
  have hm := avg_range norm_linear p.continuous p.pinched ht
  exact ⟨hm.1,hm.2,avg_range norm_triangular p.continuous p.pinched ht⟩

theorem Morse.inv_diff (p : Morse R α β) (ha : 0 < α) (hx : x ∈ win R α) :
    HasDerivAt p.inv (p.jac x) x := by
  have h := p.at_inv ha hx
  have hh := chart_diff p.critical p.dφ p.dv ha p.continuous p.pinched h.1
  have hp := p.jac_factors ha hx
  have hm := ha.trans_le hp.1
  have hq := Real.sqrt_pos.mpr (ha.trans_le hp.2.2.1)
  have ht := ((hasDerivAt_iff_tendsto_slope.mp hh).comp
    (p.inv_deleted ha hx)).inv₀ (div_pos hm hq).ne'
  rw [inv_div] at ht
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine ht.congr' ?_
  have he : ∀ᶠ y in 𝓝[≠] x, y ∈ win R α :=
    mem_nhdsWithin_of_mem_nhds ((window_open R α).mem_nhds hx)
  filter_upwards [he] with y hy
  simp only [Function.comp_apply,slope_def_field,h.2,(p.at_inv ha hy).2,inv_div]

#print axioms Morse.beta_pos
#print axioms Morse.inv_cont
#print axioms Morse.inv_deleted
#print axioms Morse.jac_factors
#print axioms Morse.inv_diff
end Helmholtz.Simple.FiniteMorse.RealArc
end
