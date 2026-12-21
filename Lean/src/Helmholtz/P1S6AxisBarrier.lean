import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Lemma 6.2, lines 2224–2237, 2374–2382. Class C. For an orbit confined horizontally, a strict energy barrier at the transverse edges keeps the horizontal momentum fixed in both time directions. -/
noncomputable section
open Filter Set Topology
namespace Helmholtz.Instability.P1Flow
namespace Axis

variable {p f x y : ℝ → ℝ} {q s a b w c : ℝ}


theorem barrier (hq : q ∈ Icc 0 s) (hc : c ≤ |p q|) (hy : |y q| ≤ w)
    (dx : Continuous x) (dy : Continuous y) (dp : ∀ r, HasDerivAt p (f r) r)
    (hin : ∀ r ∈ Icc 0 s, x r ∈ Ioo a b)
    (he : ∀ r, x r ∈ Ioo a b → |y r| = w → |p r| < c)
    (hf : ∀ r, x r ∈ Ioo a b → |y r| < w → f r = 0) :
    ∀ r ∈ Icc 0 s, |y r| < w ∧ p r = p q := by
  let H := {r | |y r| ≤ w ∧ p r = p q}
  have hp : Continuous p := continuous_iff_continuousAt.mpr fun r => (dp r).continuousAt
  have hclosed : IsClosed H := (isClosed_le dy.abs continuous_const).inter
    (isClosed_eq hp continuous_const)
  have lower (r : ℝ) (hr : r ∈ Icc 0 s) (hm : r ∈ H) : |y r| < w :=
    hm.1.lt_of_ne fun hh => (he r (hin r hr) hh).not_ge (by rwa [hm.2])
  have hsub : Icc 0 s ⊆ interior H ∪ Hᶜ := by
    intro r hr
    by_cases hm : r ∈ H
    · left
      have hn : {t | x t ∈ Ioo a b ∧ |y t| < w} ∈ 𝓝 r :=
        inter_mem (dx.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (hin r hr)))
          (dy.abs.continuousAt.preimage_mem_nhds (gt_mem_nhds (lower _ hr hm)))
      obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hn
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [Metric.ball_mem_nhds r hδ] with z hz
      have hz' := (convex_ball r δ).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t _ => (dp t).hasDerivWithinAt)
        (fun t ht => show ‖f t‖ ≤ 0 by rw [hf t (hball ht).1 (hball ht).2,norm_zero])
        (Metric.mem_ball_self hδ) hz
      rw [zero_mul] at hz'
      have he := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hz' (norm_nonneg _)))
      exact ⟨(hball hz).2.le,he.trans hm.2⟩
    exact Or.inr hm
  have hd : Disjoint (interior H) Hᶜ := disjoint_left.mpr fun _ ha hb => hb (interior_subset ha)
  have hs := (isPreconnected_Icc.subset_or_subset isOpen_interior hclosed.isOpen_compl hd hsub).resolve_right
    (fun h => h hq ⟨hy,rfl⟩)
  exact fun r hr => ⟨lower r hr (interior_subset (hs hr)),(interior_subset (hs hr) : r ∈ H).2⟩

#print axioms barrier
end Axis
end Helmholtz.Instability.P1Flow

