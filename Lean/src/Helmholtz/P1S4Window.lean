import Helmholtz.P1S4Regular

/-! Lemma 4.4, C. The bounds and measurability in the coarea
lemma follow from the ordinary compact smooth cutoffs. -/
noncomputable section
open Set Helmholtz.Data Helmholtz.ShortSymbol
open scoped ContDiff
namespace Helmholtz.P1S4Regular

structure Cutoffs (b d : Symbol) (χ : ℝ → ℝ) (l R c : ℝ) : Prop where
  lower : 0 < l
  radius : 0 < R
  angle : 0 < c
  bSmooth : ContDiff ℝ ∞ (Function.uncurry b)
  dSmooth : ContDiff ℝ ∞ (Function.uncurry d)
  χSmooth : ContDiff ℝ ∞ χ
  bCompact : HasCompactSupport (Function.uncurry b)
  dCompact : HasCompactSupport (Function.uncurry d)
  χCompact : HasCompactSupport χ
  annuli : ∀ x ξ η, b x ξ ≠ 0 → d x η ≠ 0 →
    l ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R ∧ l ≤ ‖η‖ ∧ c ≤ ‖P1S4Coarea.dir ξ + P1S4Coarea.dir η‖

variable {b d : Symbol} {χ : ℝ → ℝ} {l R c : ℝ}

private theorem bound {X : Type} [TopologicalSpace X] {f : X → ℝ}
    (hc : Continuous f) (hk : HasCompactSupport f) : ∃ A : ℝ, ∀ x, |f x| ≤ A := by
  obtain ⟨A,hA⟩ := hk.isCompact.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max A 0,?_⟩
  intro x
  by_cases hx : f x = 0
  · simp [hx]
  · rw [← Real.norm_eq_abs]
    exact (hA x (subset_tsupport f hx)).trans (le_max_left _ _)

theorem Cutoffs.window (h : Cutoffs b d χ l R c) : ∃ A : ℝ, Window b d χ l R c A := by
  obtain ⟨A,hA⟩ := bound h.bSmooth.continuous h.bCompact
  obtain ⟨B,hB⟩ := bound h.dSmooth.continuous h.dCompact
  obtain ⟨C,hC⟩ := bound h.χSmooth.continuous h.χCompact
  refine ⟨max 1 (max A (max B C)),h.lower,h.angle,zero_lt_one.trans_le (le_max_left _ _),
    ?_,?_,h.χSmooth.continuous.measurable,?_,?_,?_,h.annuli⟩
  · intro x
    exact (h.bSmooth.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  · intro x
    exact (h.dSmooth.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  · exact fun x ξ => (hA (x,ξ)).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact fun x ξ => (hB (x,ξ)).trans (((le_max_left _ _).trans
      (le_max_right _ _)).trans (le_max_right _ _))
  · exact fun x => (hC x).trans (((le_max_right _ _).trans
      (le_max_right _ _)).trans (le_max_right _ _))

theorem Cutoffs.compact (h : Cutoffs b d χ l R c) :
    ∃ K : Set (Plane × Plane), IsCompact K ∧
      ∀ (m n : Plane → ℝ) (x ζ : Plane), (x,ζ) ∉ K → principal m n b d χ x ζ = 0 := by
  obtain ⟨K,hK,hzero⟩ := compact_support (b := b) (d := d)
    h.bCompact.isCompact h.dCompact.isCompact
    (fun _ _ hb => subset_tsupport _ hb) (fun _ _ hd => subset_tsupport _ hd)
  exact ⟨K,hK,fun m n => hzero m n χ⟩

#print axioms Cutoffs.window
#print axioms Cutoffs.compact
end Helmholtz.P1S4Regular
end
