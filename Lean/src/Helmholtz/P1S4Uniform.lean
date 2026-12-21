import Helmholtz.P1S4Iterate

/-! Lemma 4.4, C. A fixed compact window simultaneously bounds
the L¹ norms of the recursively differentiated amplitudes, uniformly
in the position and the normalized variables. -/
noncomputable section
open Set MeasureTheory Helmholtz.Data Helmholtz.ShortSymbol
open scoped ContDiff
namespace Helmholtz.P1S4Phase

variable {a : ℝ} {b : Symbol} {χ : ℝ → ℝ}

theorem contained (b : Symbol) (χ : ℝ → ℝ) (p : Parameters) :
    tsupport (data b χ p) ⊆ {ξ | (p.2.1,ξ) ∈ tsupport (Function.uncurry b)} := by
  refine closure_minimal ?_ ((isClosed_tsupport _).preimage
    (show Continuous (fun ξ : Plane => (p.2.1,ξ)) by fun_prop))
  intro ξ h
  exact subset_tsupport _ (show b p.2.1 ξ ≠ 0 from fun hb => h (by simp [data,hb]))

theorem compact_data (hk : HasCompactSupport (Function.uncurry b))
    (χ : ℝ → ℝ) (p : Parameters) : HasCompactSupport (data b χ p) := by
  apply HasCompactSupport.of_support_subset_isCompact (hk.isCompact.image continuous_snd)
  intro ξ h
  exact ⟨(p.2.1,ξ),contained _ _ _ (subset_tsupport _ h),rfl⟩

def bounded (K : ℝ) (p : Parameters) :=
  ‖p.1.1‖ ≤ 1 ∧ |p.1.2| ≤ K ∧ |p.2.2| ≤ K

theorem uniform_integral (ha : 0 < a) (hb : ContDiff ℝ ∞ (Function.uncurry b))
    (hχ : ContDiff ℝ ∞ χ) (hk : HasCompactSupport (Function.uncurry b))
    (K : ℝ) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Parameters, bounded K p → ∀ L : ℝ,
      ‖∫ ξ, iterate a b χ j p ξ * exponential p.1.1 p.1.2 L ξ‖ ≤ C := by
  let X := Prod.fst '' tsupport (Function.uncurry b)
  let S := Prod.snd '' tsupport (Function.uncurry b)
  let T := (Metric.closedBall (0:Plane) 1 ×ˢ Icc (-K) K) ×ˢ (X ×ˢ Icc (-K) K)
  have hx : IsCompact X := hk.isCompact.image continuous_fst
  have hs : IsCompact S := hk.isCompact.image continuous_snd
  have ht : IsCompact T := ((isCompact_closedBall _ _).prod isCompact_Icc).prod
    (hx.prod isCompact_Icc)
  obtain ⟨D,hD⟩ := (ht.prod hs).exists_bound_of_continuousOn
    (iterate_smooth ha hb hχ j).continuous.continuousOn
  let C := max D 1
  have hc : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨C * volume.real S + 1,by positivity,?_⟩
  intro p hp L
  have hmem (ξ : Plane) (h : iterate a b χ j p ξ ≠ 0) : p.2.1 ∈ X ∧ ξ ∈ S := by
    have h' := contained _ _ p (inherited a b χ j p (subset_tsupport _ h))
    exact ⟨⟨_,h',rfl⟩,⟨_,h',rfl⟩⟩
  have hz (ξ : Plane) (h : ξ ∉ S) :
      iterate a b χ j p ξ * exponential p.1.1 p.1.2 L ξ = 0 := by
    have he : iterate a b χ j p ξ = 0 := not_not.mp (fun hξ => h (hmem ξ hξ).2)
    rw [he,zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  apply le_trans _ (le_add_of_nonneg_right zero_le_one)
  apply norm_setIntegral_le_of_norm_le_const hs.measure_lt_top
  intro ξ hξ
  rw [norm_mul,exponential_norm,mul_one]
  by_cases he : iterate a b χ j p ξ = 0
  · rw [he,norm_zero]
    exact hc.le
  · have hb : p.1.1 ∈ Metric.closedBall (0:Plane) 1 := by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact hp.1
    have hpt : p ∈ T := ⟨⟨hb,abs_le.mp hp.2.1⟩,(hmem ξ he).1,abs_le.mp hp.2.2⟩
    exact (hD (p,ξ) ⟨hpt,hξ⟩).trans (le_max_left _ _)

#print axioms contained
#print axioms compact_data
#print axioms uniform_integral
end Helmholtz.P1S4Phase
end
