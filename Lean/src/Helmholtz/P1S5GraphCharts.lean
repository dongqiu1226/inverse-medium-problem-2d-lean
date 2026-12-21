import Helmholtz.P1Observation

/-!
Class C. Lemma 5.9, source/main.tex 3221–3226.
Only chords realized by actual minimizing rays belong to a chart.
A Lipschitz inequality on pairs of witnesses forces single-valuedness,
so no arbitrary extension across glancing or seam points is needed.
-/
noncomputable section
namespace Helmholtz.P1ChordArea
open Set
open scoped NNReal
set_option maxHeartbeats 1100000

def Covers {N : ℕ} {L : ℝ≥0} (A : Charts N L) (z x : Pair) :=
  ∃ i, z ∈ A.domain i ∧ A.extend i z = x

variable {ι : Type} [Fintype ι] {L : ℝ≥0}

theorem charts_of_relation (R : ι → Pair → Pair → Prop)
    (hr : ∀ i z x w y, R i z x → R i w y → dist x y ≤ (L:ℝ)*dist z w) :
    ∃ A : Charts (Fintype.card ι) L, ∀ i z x, R i z x → Covers A z x := by
  classical
  let e := Fintype.equivFin ι
  let S (i : Fin (Fintype.card ι)) := {z : Pair | ∃ x, R (e.symm i) z x}
  let f (i : Fin (Fintype.card ι)) (z : Pair) : Pair :=
    if h : ∃ x, R (e.symm i) z x then Classical.choose h else (0,0)
  have hf (i : Fin (Fintype.card ι)) (z : Pair) (hz : z ∈ S i) :
      R (e.symm i) z (f i z) := by
    have h : ∃ x, R (e.symm i) z x := hz
    rw [show f i z = Classical.choose h by simp only [f,dif_pos h]]
    exact Classical.choose_spec h
  have hl (i : Fin (Fintype.card ι)) : LipschitzOnWith L (f i) (S i) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    exact hr _ _ _ _ _ (hf i z hz) (hf i w hw)
  refine ⟨⟨S,f,hl⟩,?_⟩
  intro i z x hx
  have h : R (e.symm (e i)) z x := by simpa using hx
  have hz : z ∈ S (e i) := ⟨x,h⟩
  refine ⟨e i,hz,?_⟩
  have hd := hr _ _ _ _ _ (hf _ _ hz) h
  rw [dist_self,mul_zero] at hd
  exact dist_le_zero.mp hd

#print axioms charts_of_relation
end Helmholtz.P1ChordArea
end
