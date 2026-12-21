import Helmholtz.P1Polygon

/-! Lemma 4.2, 883–891. Category C. Recover endpoint separation
for the compactness argument from uniqueness of the *global* flow.
Extend a solution on the rescaled interval using trajectories from
both endpoints. No uniqueness for the truncated equation is assumed. -/
noncomputable section
open Set Filter Helmholtz.P1Path
open scoped Topology
namespace Helmholtz.P1Segment

theorem piece {w : ℝ → Phase} {F : ℝ → Phase} {S : Set ℝ}
    (hs : IsClosed S) (hw : ∀ x ∈ S, HasDerivWithinAt w (F x) S x) (x : ℝ) :
    HasDerivWithinAt w (F x) S x := by
  by_cases hx : x ∈ S
  · exact hw x hx
  · have he : x ∉ closure S := by rwa [hs.closure_eq]
    rw [hasDerivWithinAt_iff_tendsto, notMem_closure_iff_nhdsWithin_eq_bot.mp he]
    exact tendsto_bot

theorem extend (Y : Phase → Phase) (Φ : Flow)
    (h0 : ∀ z, Φ 0 z = z)
    (hf : ∀ z s, HasDerivAt (fun τ => Φ τ z) (Y (Φ s z)) s)
    (u : ℝ → Phase) (t : ℝ)
    (hu : ∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt u (t • Y (u s)) (Icc 0 1) s) :
    ∃ w : ℝ → Phase, w 0 = u 0 ∧ w 1 = u 1 ∧
      ∀ s, HasDerivAt w (t • Y (w s)) s := by
  let w := fun s : ℝ => if s < 0 then Φ (t*s) (u 0)
    else if 1 < s then Φ (t*(s-1)) (u 1) else u s
  have mid : EqOn w u (Icc 0 1) := by
    intro s hs
    simp [w,not_lt.mpr hs.1, not_lt.mpr hs.2]
  have left : EqOn w (fun s => Φ (t*s) (u 0)) (Iic 0) := by
    intro s hs
    rcases (show s ≤ 0 from hs).eq_or_lt with rfl|h
    · simp [w,h0]
    · simp [w,h]
  have right : EqOn w (fun s => Φ (t*(s-1)) (u 1)) (Ici 1) := by
    intro s hs
    rcases (show 1 ≤ s from hs).eq_or_lt with h|h
    · subst s; simp [w,h0]
    · simp [w,h,not_lt.mpr (zero_le_one.trans h.le)]
  let F := fun s => t • Y (w s)
  have hl : ∀ s, HasDerivWithinAt w (F s) (Iic 0) s := by
    apply piece isClosed_Iic
    intro s hs
    have hd : HasDerivAt (fun r => Φ (t*r) (u 0)) (t • Y (Φ (t*s) (u 0))) s := by
      simpa only [Function.comp_def,mul_one,id_eq] using
        (hf (u 0) (t*s)).scomp s ((hasDerivAt_id' s).const_mul t)
    unfold F
    rw [left hs]
    exact hd.hasDerivWithinAt.congr (fun _ h => left h) (left hs)
  have hr : ∀ s, HasDerivWithinAt w (F s) (Ici 1) s := by
    apply piece isClosed_Ici
    intro s hs
    have hd : HasDerivAt (fun r => Φ (t*(r-1)) (u 1)) (t • Y (Φ (t*(s-1)) (u 1))) s := by
      simpa only [Function.comp_def,mul_one,id_eq] using
        (hf (u 1) (t*(s-1))).scomp s (((hasDerivAt_id' s).sub_const 1).const_mul t)
    unfold F
    rw [right hs]
    exact hd.hasDerivWithinAt.congr (fun _ h => right h) (right hs)
  have hm : ∀ s, HasDerivWithinAt w (F s) (Icc 0 1) s := by
    apply piece isClosed_Icc
    intro s hs
    unfold F
    rw [mid hs]
    exact (hu s hs).congr (fun _ h => mid h) (mid hs)
  refine ⟨w,mid (left_mem_Icc.mpr zero_le_one),mid (right_mem_Icc.mpr zero_le_one),?_⟩
  intro s
  have h := (hl s).union ((hm s).union (hr s))
  rw [Icc_union_Ici_eq_Ici zero_le_one,Iic_union_Ici,hasDerivWithinAt_univ] at h
  exact h

/-- Identifies the end of every solution of the normalized interval
problem with the actual flow. The zero-time case uses the ordinary MVT. -/
theorem endpoint (Y : Phase → Phase) (Φ : Flow)
    (h0 : ∀ z, Φ 0 z = z)
    (hf : ∀ z s, HasDerivAt (fun τ => Φ τ z) (Y (Φ s z)) s)
    (u : ℝ → Phase) (t : ℝ)
    (hu : ∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt u (t • Y (u s)) (Icc 0 1) s)
    (uniq : ∀ z : ℝ → Phase, z 0 = u 0 → (∀ s, HasDerivAt z (Y (z s)) s) →
      ∀ s, z s = Φ s (u 0)) :
    u 1 = Φ t (u 0) := by
  obtain ⟨w,hw,he,hder⟩ := extend Y Φ h0 hf u t hu
  by_cases ht : t = 0
  · subst t
    have hb (s : ℝ) (_ : s ∈ (univ : Set ℝ)) : ‖deriv w s‖ ≤ 0 := by
      simp [(hder s).deriv]
    have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun s _ => (hder s).differentiableAt) hb (mem_univ 0) (mem_univ 1)
    rw [hw,he,zero_mul] at h
    rw [h0]
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  let z := fun s : ℝ => w (t⁻¹*s)
  have hd (s : ℝ) : HasDerivAt z (Y (z s)) s := by
    simpa only [Function.comp_def,mul_one,id_eq,inv_smul_smul₀ ht,z] using
      (hder (t⁻¹*s)).scomp s ((hasDerivAt_id' s).const_mul t⁻¹)
  have h := uniq z (by simp [z,hw]) hd t
  simpa only [z,inv_mul_cancel₀ ht,he] using h

#print axioms piece
#print axioms extend
#print axioms endpoint
end Helmholtz.P1Segment
end

