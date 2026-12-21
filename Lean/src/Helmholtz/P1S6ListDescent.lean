import Mathlib.Order.Basic
import Mathlib.Data.List.Pairwise

/-! Lemma 6.2, lines 2462–2489. Class C. Any nonmonotone path in a linearly ordered family of patches has an adjacent descent. The order dual handles the other incident cone. -/
namespace Helmholtz.Instability.P1HS.Cone

theorem descent {ι : Type} [LinearOrder ι] (L : List ι)
    (h : ¬ L.Pairwise (· ≤ ·)) :
    ∃ H i j T, L = H ++ i :: j :: T ∧ j < i := by
  induction L with
  | nil => exact False.elim (h List.Pairwise.nil)
  | cons i L ih =>
    by_cases hs : L.Pairwise (· ≤ ·)
    · cases L with
      | nil => exact False.elim (h (by simp))
      | cons j T =>
        refine ⟨[],i,j,T,rfl,lt_of_not_ge ?_⟩
        intro hij
        apply h
        refine List.pairwise_cons.mpr ⟨?_,hs⟩
        intro k hk
        rcases List.mem_cons.mp hk with rfl|hk
        · exact hij
        exact hij.trans ((List.pairwise_cons.mp hs).1 k hk)
    obtain ⟨H,j,k,T,he,hk⟩ := ih hs
    exact ⟨i::H,j,k,T,by rw [he,List.cons_append],hk⟩

#print axioms descent
end Helmholtz.Instability.P1HS.Cone

