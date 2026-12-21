import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Lemma 6.2, lines 2224–2237, 2374–2382. Class C. Start with just one visit. The ray lifts every signed horizontal segment that lies entirely inside the strip. -/
noncomputable section
open Filter Set Topology
namespace Helmholtz.Instability.P1Flow
namespace Axis

variable {p f x y : ℝ → ℝ} {q s a b w c : ℝ}


theorem flat_interval {p : ℝ → ℝ} {r : ℝ} (hr : ∀ᶠ t in 𝓝 r, HasDerivAt p 0 t) :
    ∀ᶠ t in 𝓝 r, p t = p r := by
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp hr
  filter_upwards [Metric.ball_mem_nhds r hδ] with t ht
  have h := (convex_ball r δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (show HasDerivAt p 0 u from hb hu).hasDerivWithinAt)
    (fun _ _ => show ‖(0:ℝ)‖ ≤ 0 by simp) (Metric.mem_ball_self hδ) ht
  rw [zero_mul] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

theorem rigid {J : Set ℝ} (hJ : IsPreconnected J) (h₀ : (0:ℝ) ∈ J)
    (hc : c ≤ |p 0|) (hy : |y 0| ≤ w)
    (dx : ∀ r, HasDerivAt x (2*p r) r) (dy : Continuous y) (dp : ∀ r, HasDerivAt p (f r) r)
    (hin : ∀ r ∈ J, x 0 + 2*p 0*r ∈ Ioo a b)
    (he : ∀ r, x r ∈ Ioo a b → |y r| = w → |p r| < c)
    (hf : ∀ r, x r ∈ Ioo a b → |y r| < w → f r = 0) :
    ∀ r ∈ J, |y r| < w ∧ p r = p 0 ∧ x r = x 0 + 2*p 0*r := by
  let H := {r | |y r| ≤ w ∧ p r = p 0 ∧ x r = x 0 + 2*p 0*r}
  have hx : Continuous x := continuous_iff_continuousAt.mpr fun r => (dx r).continuousAt
  have hp : Continuous p := continuous_iff_continuousAt.mpr fun r => (dp r).continuousAt
  have hz : Continuous (fun r => x 0 + 2*p 0*r) := by fun_prop
  have hclosed : IsClosed H := (isClosed_le dy.abs continuous_const).inter
    ((isClosed_eq hp continuous_const).inter (isClosed_eq hx hz))
  have lower (r : ℝ) (hr : r ∈ J) (hm : r ∈ H) : x r ∈ Ioo a b ∧ |y r| < w := by
    have hh : x r ∈ Ioo a b := by rw [hm.2.2];exact hin r hr
    exact ⟨hh,hm.1.lt_of_ne fun he' => (he r hh he').not_ge (by rwa [hm.2.1])⟩
  have hsub : J ⊆ interior H ∪ Hᶜ := by
    intro r hr
    by_cases hm : r ∈ H
    · left
      have h₁ := hx.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (lower r hr hm).1)
      have h₂ := dy.abs.continuousAt.preimage_mem_nhds (gt_mem_nhds (lower r hr hm).2)
      have h₃ : ∀ᶠ t in 𝓝 r, p t = p 0 := by
        have hh : ∀ᶠ t in 𝓝 r, HasDerivAt p 0 t := by
          filter_upwards [h₁,h₂] with t ht hu
          rw [← hf t ht hu]
          exact dp t
        exact (flat_interval hh).mono (fun _ h => h.trans hm.2.1)
      have h₄ : ∀ᶠ t in 𝓝 r, HasDerivAt (fun u => x u - 2*p 0*u) 0 t := by
        filter_upwards [h₃] with t ht
        simpa only [ht,sub_self,mul_one] using! (dx t).sub ((hasDerivAt_id' t).const_mul (2*p 0))
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [h₂,h₃,flat_interval h₄] with t ht hu hv
      refine ⟨(show |y t| < w from ht).le,hu,?_⟩
      linarith [hm.2.2]
    exact Or.inr hm
  have hd : Disjoint (interior H) Hᶜ := disjoint_left.mpr fun _ ha hb => hb (interior_subset ha)
  have hs := (hJ.subset_or_subset isOpen_interior hclosed.isOpen_compl hd hsub).resolve_right
    (fun h => h h₀ ⟨hy,rfl,by simp⟩)
  intro r hr
  have hh : r ∈ H := interior_subset (hs hr)
  exact ⟨(lower r hr hh).2,hh.2⟩

#print axioms flat_interval
#print axioms rigid
end Axis
end Helmholtz.Instability.P1Flow

