import ScPhaseGrid

/-!
Lemma 4.8, lines 1234–1244. A single grid width works
on every input rectangle. Spatial cells which do not meet
give a zero product pointwise, with no appeal to the flow.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Concentration hiding Plane
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.EscapeGraph
open Metric


variable {ε δ r B ρ d : ℝ} {f g : Fn} {N J : ℕ}

theorem grid_enlargement (P : PlaneGrid g ε J) (he : 0 < ε)
    (hf : ∀ p ∈ tsupport g, ‖p‖ ∈ Icc r B) (hd : 4*ε ≤ δ) (j : Fin J) :
    let R := B+3*ε
    EnlargedCut R (P.cell j) ∧ ∃ β : Fn, ContDiff ℝ ∞ β ∧
      EnlargedCut R β ∧ padded ε (P.cell j) β ∧
      ∀ a : Fn, targets (tsupport (separatedSymbol a (P.cell j))) β δ := by
  let b : ContDiffBump (P.center j) := ⟨2*ε,3*ε,by positivity,by linarith⟩
  let β := fun x : Plane ↦ b x
  have hs (x : Plane) (hx : x ∈ tsupport β) : dist x (P.center j) ≤ 3*ε := by
    change x ∈ tsupport b at hx
    rw [b.tsupport_eq,mem_closedBall] at hx
    exact hx
  have hk : IsCompact (tsupport β) :=
    (isCompact_closedBall (P.center j) (3*ε)).of_isClosed_subset isClosed_closure
      (fun _ hx ↦ mem_closedBall.mpr (hs _ hx))
  refine ⟨⟨(P.smooth j).continuous,P.compact j,P.range j,?_⟩,
    β,b.contDiff,⟨(show ContDiff ℝ ∞ β from b.contDiff).continuous,hk,fun x ↦ ⟨b.nonneg,b.le_one⟩,?_⟩,?_,?_⟩
  · intro x hx
    by_contra h
    linarith [(hf _ (P.contained j (subset_closure h))).2]
  · intro x hx
    by_contra h
    have ht := hs x (subset_closure h)
    rw [dist_eq_norm_sub] at ht
    linarith [(hf _ (P.base j)).2,norm_sub_norm_le x (P.center j)]
  · intro η hη ξ hξ
    apply b.one_of_mem_closedBall
    rw [mem_closedBall]
    have h := P.proximity j η hη
    rw [dist_comm] at h
    linarith [dist_triangle ξ η (P.center j)]
  intro a z hz η hη
  have h₁ := P.proximity j z.2 (box_support _ _ hz).2
  have h₂ := hs η hη
  rw [dist_comm] at h₁ h₂
  linarith [dist_triangle z.2 (P.center j) η]

theorem grid_overlap (X : PlaneGrid f ε N)
    (hb : ∀ x ∈ tsupport f, ‖x‖ ≤ ρ) (he : 4*ε < d)
    {i j : Fin N} {y : Plane} (hy : y ∈ tsupport (X.cell i))
    (hy' : y ∈ tsupport (X.cell j)) (p q : Fn) :
    overlap (separatedSymbol (X.cell i) p) (separatedSymbol (X.cell j) q) d ρ := by
  intro u hu v hv
  have h₁ := (box_support _ _ hu).1
  have h₂ := (box_support _ _ hv).1
  refine ⟨?_,hb _ (X.contained j h₂)⟩
  linarith [dist_triangle u.1 y v.1,cell_diameter X h₁ hy,cell_diameter X hy' h₂]

theorem grid_join (X : PlaneGrid f ε N)
    (hb : ∀ x ∈ tsupport f, ‖x‖ ≤ ρ) (he : 2*ε < d)
    {w : Fn} {γ : ℝ}
    (hw : ∀ x y : Plane, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ → dist x y < d → |w x - w y| ≤ γ/2)
    {i : Fin N} {y : Plane} (hy : y ∈ tsupport (X.cell i)) (p : Fn) :
    spatialJoin (separatedSymbol (X.cell i) p) w γ y := by
  intro u hu
  have hx := (box_support _ _ hu).1
  exact hw _ _ (hb _ (X.contained i hx)) (hb _ (X.contained i hy))
    ((cell_diameter X hx hy).trans_lt he)

theorem right_vanish (X : PlaneGrid f ε N)
    {i : Fin N} {y : Plane} (hy : y ∉ tsupport (X.cell i))
    (p : Fn) (h : ℝ) (u : Signal) :
    rightRow h (X.cell i) p u y = 0 := by
  have h₀ : X.cell i y = 0 := by
    by_contra h
    exact hy (subset_closure h)
  simp [rightRow,h₀]

#print axioms grid_enlargement
#print axioms grid_overlap
#print axioms grid_join
#print axioms right_vanish

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
