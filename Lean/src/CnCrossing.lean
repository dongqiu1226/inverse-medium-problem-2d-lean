import CircleReduction

/-!
Appendix A. A point on an embedded moving boundary cannot enter twice
through a regular level whose time crossing is always outwards. The
initial and terminal times are included in the crossing test. Neither
an ordered family of domains nor a global value for the crossing time
is an input here.
-/
noncomputable section
open Filter Set
open scoped Topology
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Evolution

variable {g : ℝ → ℝ} {x y a b d : ℝ}

/-- A proof using only the derivative at the contact point. The
function need not be differentiable away from its zero set. -/
theorem crossing_sides (h : HasDerivAt g d x) (hd : 0 < d) (hx : g x = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, |s| < r →
      (0 < s → 0 < g (x+s)) ∧ (s < 0 → g (x+s) < 0) := by
  have ht := (hasDerivAt_iff_tendsto_slope_zero.mp h).eventually (Ioi_mem_nhds hd)
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhdsWithin_iff.mp ht
  refine ⟨r,hr,?_⟩
  intro s hs
  have hq (he : s ≠ 0) : 0 < s⁻¹*g (x+s) := by
    have hm : s ∈ Metric.ball (0:ℝ) r := by rwa [Metric.mem_ball,Real.dist_eq,sub_zero]
    have hu : 0 < s⁻¹ • (g (x+s)-g x) := hb ⟨hm,he⟩
    simpa only [smul_eq_mul,hx,sub_zero] using hu
  constructor
  · intro hp
    exact pos_of_mul_pos_right (hq hp.ne') (inv_pos.mpr hp).le
  · intro hn
    have hi := inv_lt_zero.mpr hn
    rcases mul_pos_iff.mp (hq hn.ne) with h₀ | h₀
    · exact (h₀.1.not_ge hi.le).elim
    · exact h₀.2

theorem after_contact (h : HasDerivAt g d x) (hd : 0 < d) (hx : g x = 0)
    (hxy : x < y) : ∃ u ∈ Ioo x y, 0 < g u := by
  obtain ⟨r,hr,hs⟩ := crossing_sides h hd hx
  let t := min (r/2) ((y-x)/2)
  have ht : 0 < t := lt_min (half_pos hr) (half_pos (sub_pos.mpr hxy))
  have ht' : |t| < r := by
    rw [abs_of_pos ht]
    exact (min_le_left _ _).trans_lt (by linarith)
  refine ⟨x+t,⟨lt_add_of_pos_right _ ht,?_⟩,(hs t ht').1 ht⟩
  have hu : t ≤ (y-x)/2 := min_le_right _ _
  linarith

theorem before_contact (h : HasDerivAt g d y) (hd : 0 < d) (hy : g y = 0)
    (hxy : x < y) : ∃ u ∈ Ioo x y, g u < 0 := by
  obtain ⟨r,hr,hs⟩ := crossing_sides h hd hy
  let t := min (r/2) ((y-x)/2)
  have ht : 0 < t := lt_min (half_pos hr) (half_pos (sub_pos.mpr hxy))
  have ht' : |-t| < r := by
    rw [abs_neg,abs_of_pos ht]
    exact (min_le_left _ _).trans_lt (by linarith)
  refine ⟨y+(-t),⟨?_,by linarith⟩,(hs (-t) ht').2 (neg_neg_of_pos ht)⟩
  have hu : t ≤ (y-x)/2 := min_le_right _ _
  linarith

/-- Between a positive and a nonpositive value there would have to
be a first zero. Positive derivative there gives a still earlier zero. -/
theorem first_contact_impossible (hab : a ≤ b) (hc : ContinuousOn g (Icc a b))
    (hd : ∀ t ∈ Icc a b, g t = 0 → ∃ v : ℝ, 0 < v ∧ HasDerivAt g v t)
    (ha : 0 < g a) (hb : g b ≤ 0) : False := by
  let Z := Icc a b ∩ g ⁻¹' ({0} : Set ℝ)
  have hk : IsCompact Z := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hne : Z.Nonempty := by
    obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc' hab hc (show (0:ℝ) ∈ Icc (g b) (g a)
      from ⟨hb,ha.le⟩)
    exact ⟨u,hu,hu'⟩
  obtain ⟨t,ht,hm⟩ := hk.exists_isMinOn hne continuousOn_id
  have he : g t = 0 := ht.2
  have hl : a < t := lt_of_le_of_ne ht.1.1 (fun h => ha.ne' (h.symm ▸ he))
  obtain ⟨v,hv,h⟩ := hd t ht.1 he
  obtain ⟨s,hs,hg⟩ := before_contact h hv he hl
  have hs' : s ≤ b := hs.2.le.trans ht.1.2
  have hc' : ContinuousOn g (Icc a s) := hc.mono (Icc_subset_Icc le_rfl hs')
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc' hs.1.le hc'
    (show (0:ℝ) ∈ Icc (g s) (g a) from ⟨hg.le,ha.le⟩)
  have huZ : u ∈ Z := ⟨⟨hu.1,hu.2.trans hs'⟩,hu'⟩
  exact (not_lt.mpr (show t ≤ u from hm huZ)) (hu.2.trans_lt hs.2)

theorem strict_inclusion_time (hab : a < b) (hc : ContinuousOn g (Icc a b))
    (hd : ∀ t ∈ Icc a b, g t = 0 → ∃ v : ℝ, 0 < v ∧ HasDerivAt g v t)
    (hb : g b ≤ 0) : g a < 0 := by
  by_contra! h
  rcases h.eq_or_lt with h₀ | h₀
  · obtain ⟨v,hv,hg⟩ := hd a (left_mem_Icc.mpr hab.le) h₀.symm
    obtain ⟨s,hs,hs'⟩ := after_contact hg hv h₀.symm hab
    have hi := Icc_subset_Icc hs.1.le (le_refl b)
    exact first_contact_impossible hs.2.le (hc.mono hi) (fun t ht => hd t (hi ht)) hs' hb
  · exact first_contact_impossible hab.le hc hd h₀ hb

#print axioms crossing_sides
#print axioms after_contact
#print axioms before_contact
#print axioms first_contact_impossible
#print axioms strict_inclusion_time

end Helmholtz.Concentration.Shortening.Rounding.Evolution
end
