import FinitePotentials

/-!
Appendix A. Midpoint tests use two pointwise derivatives on the
unsmoothed side. Only the final, smoothed function needs continuity
of its second derivative. This permits smoothing after the center
patch without differentiating its Hessian under an integral.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace Helmholtz.Concentration.Shortening.Rounding

def midpointTest (f : ℝ → ℝ) (c t : ℝ) : Prop :=
  c*t^2 + 2*f 0 ≤ f t + f (-t)

theorem symmetric_lower {f v a : ℝ → ℝ} {c t : ℝ} (ht : 0 ≤ t)
    (h : ∀ s, |s| ≤ t → HasDerivAt f (v s) s ∧ HasDerivAt v (a s) s ∧ c ≤ a s) :
    midpointTest f c t := by
  let F := fun s => f s + f (-s) - c*s^2
  let V := fun s => v s - v (-s) - c*(2*s)
  have hd (s) (hs : s ∈ Icc 0 t) :
      HasDerivAt F (V s) s ∧ HasDerivAt V (a s+a (-s)-2*c) s ∧ 0 ≤ a s+a (-s)-2*c := by
    have hl : |s| ≤ t := by rw [abs_of_nonneg hs.1]; exact hs.2
    obtain ⟨hs₁,hs₂,hs₃⟩ := h s hl
    obtain ⟨hn₁,hn₂,hn₃⟩ := h (-s) (by rwa [abs_neg])
    have hi := hasDerivAt_id' s
    have hj := hn₁.comp s hi.neg
    have hk := hn₂.comp s hi.neg
    refine ⟨?_,?_,by linarith⟩
    · convert (hs₁.add hj).sub ((hi.pow 2).const_mul c) using 1 <;> try rfl
      all_goals simp [F,V,Function.comp_def] <;> ring
    · convert (hs₂.sub hk).sub ((hi.const_mul 2).const_mul c) using 1 <;> try rfl
      all_goals simp [V,Function.comp_def] <;> ring
  have hv : MonotoneOn V (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun s hs => (hd s hs).2.1.continuousAt.continuousWithinAt
    · exact fun s hs => (hd s (interior_subset hs)).2.1.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hd s (interior_subset hs)).2.1.deriv]
      exact (hd s (interior_subset hs)).2.2
  have hf : MonotoneOn F (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun s hs => (hd s hs).1.continuousAt.continuousWithinAt
    · exact fun s hs => (hd s (interior_subset hs)).1.differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' := interior_subset hs
      rw [(hd s hs').1.deriv]
      have hz : V 0 = 0 := by simp [V]
      rw [← hz]
      exact hv (left_mem_Icc.mpr ht) hs' hs'.1
  have hfinal := hf (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  simp only [F,neg_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at hfinal
  unfold midpointTest
  linarith

theorem midpoint_recover {f v a : ℝ → ℝ} {c : ℝ}
    (h₁ : ∀ t, HasDerivAt f (v t) t) (h₂ : ∀ t, HasDerivAt v (a t) t)
    (hc : ContinuousAt a 0)
    (hl : ∀ᶠ t in 𝓝[>] (0:ℝ), midpointTest f c t) : c ≤ a 0 := by
  by_contra! h
  let b := (a 0+c)/2
  have hb : a 0 < b := by unfold b; linarith
  have hb' : b < c := by unfold b; linarith
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp (hc (Iio_mem_nhds hb))
  have hu' : ∀ᶠ t in 𝓝[>] (0:ℝ), t < r :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)
  obtain ⟨t,ht,ht',ht''⟩ := (hl.and (hu'.and (self_mem_nhdsWithin :
    ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioi (0:ℝ)))).exists
  have hp : 0 < t := ht''
  have hneg : midpointTest (fun s => -f s) (-b) t := by
    refine symmetric_lower (v := fun s => -v s) (a := fun s => -a s) hp.le ?_
    intro s hs
    have hs' : s ∈ Metric.ball (0:ℝ) r := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero]
      exact hs.trans_lt ht'
    exact ⟨(h₁ s).neg,(h₂ s).neg,neg_le_neg (show a s < b from hu hs').le⟩
  unfold midpointTest at ht hneg
  linarith [mul_lt_mul_of_pos_right hb' (by positivity : 0 < t^2)]

#print axioms symmetric_lower
#print axioms midpoint_recover

end Helmholtz.Concentration.Shortening.Rounding
end
