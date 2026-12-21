import UniformLife

/-!
Appendix A. Elementary signs at a space-time minimum on the closed
periodic cylinder. The time derivative is taken from the past at the
last time slice. The spatial extremum may occur at the identified seam.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace Helmholtz.Concentration.Shortening

theorem terminal_slope {f g : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (hg : Continuous g)
    (hd : ∀ s ∈ Ioc 0 t, HasDerivAt f (g s) s)
    (hf : ∀ s ∈ Icc 0 t, f t ≤ f s) : g t ≤ 0 := by
  by_contra! h
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt continuous_const hg).mem_nhds h)
  let a := t - min (t/2) (δ/2)
  have hp : 0 < a := by
    unfold a
    linarith [min_le_left (t/2) (δ/2)]
  have ha : a < t := sub_lt_self _ (lt_min (by positivity) (by positivity))
  have hi (s : ℝ) (hs : s ∈ Icc a t) : s ∈ Ioc 0 t := ⟨hp.trans_le hs.1,hs.2⟩
  have hu : StrictMonoOn f (Icc a t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun s hs => (hd s (hi s hs)).continuousAt.continuousWithinAt
    · intro s hs
      have hs' := interior_subset hs
      rw [(hd s (hi s hs')).deriv]
      apply hb
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      have hl : t-δ/2 ≤ a := by unfold a; linarith [min_le_right (t/2) (δ/2)]
      constructor <;> linarith [hs'.1,hs'.2]
  exact (not_lt.mpr (hf a ⟨hp.le,ha.le⟩))
    (hu (left_mem_Icc.mpr ha.le) (right_mem_Icc.mpr ha.le) ha)

theorem seam_min {f : ℝ → ℝ} (hp : Function.Periodic f 1)
    {x : ℝ} (hx : x ∈ Icc 0 1) (hm : ∀ y ∈ Icc 0 1, f x ≤ f y) :
    ∀ y ∈ Ioo (-1) 2, f x ≤ f y := by
  intro y hy
  rcases lt_or_ge y 0 with h | h
  · rw [← hp y]
    exact hm _ ⟨by linarith [hy.1],by linarith⟩
  rcases le_or_gt y 1 with h' | h'
  · exact hm _ ⟨h,h'⟩
  · have he := hp (y-1)
    rw [sub_add_cancel] at he
    rw [he]
    exact hm _ ⟨by linarith,by linarith [hy.2]⟩

theorem spatial_signs {f g d : ℝ → ℝ} (hp : Function.Periodic f 1)
    (hd : Continuous d) (hg : ∀ x, HasDerivAt f (g x) x)
    (hg' : ∀ x, HasDerivAt g (d x) x) {x : ℝ} (hx : x ∈ Icc 0 1)
    (hm : ∀ y ∈ Icc 0 1, f x ≤ f y) : g x = 0 ∧ 0 ≤ d x := by
  have he := seam_min hp hx hm
  have hi : x ∈ Ioo (-1:ℝ) 2 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hl : IsLocalMin f x := by
    filter_upwards [isOpen_Ioo.mem_nhds hi] with y hy
    exact he y hy
  have hz := hl.hasDerivAt_eq_zero (hg x)
  refine ⟨hz,?_⟩
  by_contra! h
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt hd continuous_const).mem_nhds h)
  let b := x + min (δ/2) (1/2)
  have h₁ : x < b := lt_add_of_pos_right _ (lt_min (by positivity) (by norm_num))
  have h₂ : b < 2 := by unfold b; linarith [hx.2,min_le_right (δ/2) (1/2)]
  have hs : StrictAntiOn g (Icc x b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact fun s _ => (hg' s).continuousAt.continuousWithinAt
    · intro s h'
      have h₃ := interior_subset h'
      rw [(hg' s).deriv]
      apply hb
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      have h₄ : b ≤ x + δ/2 := by unfold b; linarith [min_le_left (δ/2) (1/2)]
      constructor <;> linarith [h₃.1,h₃.2]
  have hf : StrictAntiOn f (Icc x b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact fun s _ => (hg s).continuousAt.continuousWithinAt
    · intro s h'
      have hh := interior_subset h'
      rw [interior_Icc] at h'
      rw [(hg s).deriv,← hz]
      exact hs (left_mem_Icc.mpr h₁.le) hh h'.1
  exact (not_lt.mpr (he b ⟨hi.1.trans h₁,h₂⟩))
    (hf (left_mem_Icc.mpr h₁.le) (right_mem_Icc.mpr h₁.le) h₁)

#print axioms terminal_slope
#print axioms seam_min
#print axioms spatial_signs

end Helmholtz.Concentration.Shortening
end
