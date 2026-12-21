import Helmholtz.Interfaces

/-! Lemma 4.2, lines 845–891, C. The modulus of continuity and the
perturbation estimate for Hamiltonian fields follow from the C¹ jet
on compact sets. No Hölder exponent is imposed on a limiting field. -/
noncomputable section
open Set Filter Helmholtz.Interfaces Helmholtz.Data InnerProductSpace
open scoped Topology
namespace Helmholtz.P1S4Jet

def osc (Y : Pair → Pair) (K : Set Pair) (r : ℝ) : Set ℝ :=
  {t | t = 0 ∨ ∃ x ∈ K, ∃ y ∈ K, ‖x-y‖ ≤ r ∧ t = ‖Y x-Y y‖}

theorem modulus {K : Set Pair} (hk : IsCompact K) (Y : Pair → Pair) (hy : Continuous Y) :
    ∃ (B : ℝ) (ω : ℝ → ℝ), 0 ≤ B ∧ (∀ x ∈ K, ‖Y x‖ ≤ B) ∧
      Monotone ω ∧ ContinuousAt ω 0 ∧ ω 0 = 0 ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖Y x-Y y‖ ≤ ω ‖x-y‖ := by
  obtain ⟨b,hb⟩ := hk.exists_bound_of_continuousOn hy.continuousOn
  let B := max b 0
  have hB : 0 ≤ B := le_max_right _ _
  have hbound (x) (hx : x ∈ K) : ‖Y x‖ ≤ B := (hb x hx).trans (le_max_left _ _)
  let w := fun r => sSup (osc Y K r)
  have hn (r : ℝ) : (osc Y K r).Nonempty := ⟨0,.inl rfl⟩
  have hu (r : ℝ) : BddAbove (osc Y K r) := by
    refine ⟨B+B,?_⟩
    rintro t (rfl|⟨x,hx,y,hy',_,rfl⟩)
    · positivity
    exact (norm_sub_le _ _).trans (add_le_add (hbound _ hx) (hbound _ hy'))
  have hp (r) : 0 ≤ w r := le_csSup (hu _) (.inl rfl)
  have he : w 0 = 0 := by
    refine le_antisymm (csSup_le (hn _) ?_) (hp _)
    rintro t (rfl|⟨x,_,y,_,hxy,rfl⟩)
    · exact le_rfl
    have h := sub_eq_zero.mp (norm_le_zero_iff.mp hxy)
    simp [h]
  refine ⟨B,w,hB,hbound,?_,?_,he,?_⟩
  · intro a b hab
    refine csSup_le_csSup (hu b) (hn a) ?_
    rintro t (ht|⟨x,hx,y,hy',hxy,rfl⟩)
    · exact .inl ht
    exact .inr ⟨x,hx,y,hy',hxy.trans hab,rfl⟩
  · apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,hc⟩ := Metric.uniformContinuousOn_iff.mp
      (hk.uniformContinuousOn_of_continuous hy.continuousOn) (ε/2) (by positivity)
    refine ⟨δ,hδ,?_⟩
    intro r hr
    rw [he,Real.dist_eq,sub_zero,abs_of_nonneg (hp _)]
    refine lt_of_le_of_lt (csSup_le (hn _) ?_) (half_lt_self hε)
    rintro t (rfl|⟨x,hx,y,hy',hxy,rfl⟩)
    · positivity
    rw [← dist_eq_norm]
    apply le_of_lt (hc x hx y hy' ?_)
    rw [dist_zero_right] at hr
    rw [dist_eq_norm]
    exact hxy.trans_lt ((le_abs_self r).trans_lt hr)
  · intro x hx y hy'
    exact le_csSup (hu _) (.inr ⟨x,hx,y,hy',le_rfl,rfl⟩)

abbrev Jet := ℝ × Plane × Plane

def jet (a : Plane → ℝ) (z : Pair) : Jet := (a z.1,z.2,gradient a z.1)

def field (q : Jet) : Pair :=
  ((2 / q.1) • q.2.1, (‖q.2.1‖^2 / q.1^2) • q.2.2)

theorem jet_cont {a : Plane → ℝ} (ha : ContDiff ℝ 1 a) : Continuous (jet a) := by
  have hg : Continuous (gradient a) :=
    (toDual ℝ Plane).symm.continuous.comp (ha.continuous_fderiv one_ne_zero)
  exact (ha.continuous.comp continuous_fst).prodMk
    (continuous_snd.prodMk (hg.comp continuous_fst))

theorem field_cont {q : Jet} (hq : q.1 ≠ 0) : ContinuousAt field q := by
  unfold field
  fun_prop (disch := simp [hq])

theorem continuous {a : Plane → ℝ} (ha : ContDiff ℝ 1 a) (hp : ∀ x, 0 < a x) :
    Continuous (Hamilton a) := by
  rw [continuous_iff_continuousAt]
  intro z
  exact (field_cont (q:=jet a z) (hp _).ne').comp (jet_cont ha).continuousAt

theorem closeness {K : Set Pair} (hk : IsCompact K) {a : Plane → ℝ}
    (ha : ContDiff ℝ 1 a) (hp : ∀ x, 0 < a x) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : Plane → ℝ, ∀ z ∈ K,
      |m z.1-a z.1| + ‖fderiv ℝ m z.1 - fderiv ℝ a z.1‖ < δ →
      ‖Hamilton m z - Hamilton a z‖ ≤ ε := by
  let S := jet a '' K
  have hs : IsCompact S := hk.image (jet_cont ha)
  have hopen : IsOpen {q : Jet | q.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const
  have hsub : S ⊆ {q : Jet | q.1 ≠ 0} := by
    rintro _ ⟨z,_,rfl⟩
    exact (hp _).ne'
  obtain ⟨r,hr,hsmall⟩ := hs.exists_cthickening_subset_open hopen hsub
  have hc : ContinuousOn field (Metric.cthickening r S) :=
    fun _ h => (field_cont (hsmall h)).continuousWithinAt
  obtain ⟨d,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hs.cthickening.uniformContinuousOn_of_continuous hc) ε he
  refine ⟨min r d,lt_min hr hd,?_⟩
  intro m z hz h
  have hnorm : ‖gradient m z.1-gradient a z.1‖ = ‖fderiv ℝ m z.1-fderiv ℝ a z.1‖ := by
    unfold gradient
    rw [← map_sub,LinearIsometryEquiv.norm_map]
  have hdist : dist (jet m z) (jet a z) < min r d := by
    have h₁ := (le_add_of_nonneg_right (norm_nonneg _)).trans_lt h
    have h₂ := (le_add_of_nonneg_left (abs_nonneg _)).trans_lt h
    have h₃ := (abs_nonneg _).trans_lt h₁
    simp only [jet,Prod.dist_eq,Real.dist_eq,dist_self,max_lt_iff]
    rw [dist_eq_norm,hnorm]
    exact ⟨h₁,h₃,h₂⟩
  have hm : jet a z ∈ S := ⟨z,hz,rfl⟩
  have hma := Metric.mem_cthickening_of_dist_le (jet m z) _ r S hm
    (hdist.le.trans (min_le_left _ _))
  have haa := Metric.mem_cthickening_of_dist_le (jet a z) _ r S hm (by simpa using hr.le)
  rw [← dist_eq_norm]
  exact (hδ _ hma _ haa (hdist.trans_le (min_le_right _ _))).le

#print axioms modulus
#print axioms jet_cont
#print axioms field_cont
#print axioms continuous
#print axioms closeness
end Helmholtz.P1S4Jet
end
