import WFA3Resolve

/-! Nonvacuity of the phase cutoff hypotheses. Pick the compact
region and the momentum floor before the allowed radius shrinks. -/
noncomputable section
open Set Metric Helmholtz.P1Path Helmholtz.ShortSymbol
open Helmholtz.P1S4Actual Helmholtz.P1S4Test
namespace Helmholtz.WFA3

theorem active_piece {z : Phase} {b : Symbol} {d : ℝ} (P : Pieces b d)
    (hb : b z.1 z.2 ≠ 0) : ∃ i, P.part i z.1 z.2 ≠ 0 := by
  by_contra! h
  exact hb ((P.total _ _).trans (Finset.sum_eq_zero (fun i _ => h i)))

theorem available {z : Phase} (hz : z.2 ≠ 0) :
    ∃ (B : Set Phase) (R l : ℝ), IsCompact B ∧ 0 < l ∧
    ∀ r : ℝ, 0 < r → ∃ L : CutPair B R l,
      near L.incoming z r ∧ L.incoming z.1 z.2 = 1 ∧ L.out z.1 z.2 = 1 := by
  let l := ‖z.2‖ / 2
  have hl : 0 < l := half_pos (norm_pos_iff.mpr hz)
  refine ⟨closedBall z l,‖z‖+l,l,isCompact_closedBall _ _,hl,?_⟩
  intro r hr
  let d := min l r
  have hd : 0 < d := lt_min hl hr
  let b : Symbol := fun x ξ => seed d z (x,ξ)
  have hs : tsupport (Function.uncurry b) ⊆ closedBall z d := by
    apply closure_minimal _ isClosed_closedBall
    intro p hp
    rw [mem_closedBall, dist_eq_norm]
    exact (seed_support (z := p) (x := z) hd hp).le
  have hp : Pure b := ⟨seed_smooth d z,
    (isCompact_closedBall z d).of_isClosed_subset (isClosed_tsupport _) hs⟩
  have hloc : Located (closedBall z l) (‖z‖+l) l b := by
    intro p h
    have h₀ : dist p z ≤ l := (mem_closedBall.mp (hs h)).trans (min_le_left _ _)
    refine ⟨mem_closedBall.mpr h₀,?_,?_⟩
    · have h₁ : dist p.2 z.2 ≤ l := by
        rw [Prod.dist_eq] at h₀
        exact (le_max_right _ _).trans h₀
      have h₂ := norm_sub_norm_le z.2 p.2
      rw [← dist_eq_norm,dist_comm] at h₂
      unfold l at *
      linarith
    · have h₁ := norm_sub_norm_le p z
      rw [← dist_eq_norm] at h₁
      linarith
  have h₁ : b z.1 z.2 = 1 :=
    seed_core (x := z) (z := z) hd (by simpa using half_pos hd)
  exact ⟨⟨b,b,hp,hp,hloc,hloc⟩,
    fun p h => (mem_closedBall.mp (hs h)).trans (min_le_right _ _),h₁,h₁⟩

#print axioms active_piece
#print axioms available
end Helmholtz.WFA3
end
