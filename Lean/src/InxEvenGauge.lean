import InxTriangle

/-!
TeX 2377–2385. Finite formal solution of (P−V)v=Pu and recovery of
the original Born terms. X describes the permitted off-axis Cauchy
data on the patches, K describes fields supported in the patches.
No equations are assumed for the unknown coefficients v or w.
-/
noncomputable section
open Finset

namespace Helmholtz.Instability.OffAxis
variable {E : Type*} [AddCommGroup E] [Module ℂ E]

def Propagates (L : Submodule ℂ (Op E)) (P G : Op E) (X : Submodule ℂ E) : Prop :=
  ∀ A ∈ L, ∀ x ∈ X, G (A x) ∈ X ∧ P (G (A x)) = A x

def Localized (L : Submodule ℂ (Op E)) (Z : ℤ → Op E) (X K : Submodule ℂ E) : Prop :=
  ∀ a : ℤ, ∀ A ∈ L, ∀ x ∈ X, (Z a * A) x ∈ K

def EvenTerms (P G : Op E) (X : Submodule ℂ E) (V : ℕ → Op E) (u : E)
    (m : ℕ) (v : ℕ → E) : Prop :=
  v 0 = u ∧ (∀ i ≤ m, v i ∈ X ∧ (i%2=1 → v i=0)) ∧
  ∀ j < m, v (j+1) = G (force V v j) ∧ P (v (j+1)) = force V v j

variable {L : Submodule ℂ (Op E)} {Z : ℤ → Op E} {P G Q : Op E}
  {X K : Submodule ℂ E} {m D : ℕ} {B V : ℕ → Op E} {u : E} {v : ℕ → E}

theorem force_next (h : Prepared L Z P Q X D B V) (hg : Propagates L P G X)
    (hv : EvenTerms P G X V u m v) (hd : m < D) :
    G (force V v m) ∈ X ∧ P (G (force V v m)) = force V v m ∧
    ((m+1)%2=1 → G (force V v m)=0) := by
  have hi (i : ℕ) (he : i ∈ range (m+1)) :=
    hg (V (m-i+1)) (h.2.2 (m-i) (by omega)).2.1 (v i)
      (hv.2.1 i (Nat.le_of_lt_succ (mem_range.mp he))).1
  unfold force
  rw [map_sum,map_sum]
  refine ⟨X.sum_mem (fun i he ↦ (hi i he).1),sum_congr rfl (fun i he ↦ (hi i he).2),?_⟩
  intro hodd
  refine sum_eq_zero ?_
  intro i he
  have hl := mem_range.mp he
  by_cases ho : i%2=1
  · rw [(hv.2.1 i (by omega)).2 ho,map_zero,map_zero]
  · rw [(h.2.2 (m-i) (by omega)).2.2.1 (by omega),LinearMap.zero_apply,map_zero]

def updateTerm (v : ℕ → E) (m : ℕ) (x : E) (j : ℕ) :=
  if j = m+1 then x else v j

theorem previous (v : ℕ → E) (x : E) {i m : ℕ} (hi : i ≤ m) :
    updateTerm v m x i = v i := if_neg (by omega)

theorem previous_force (V : ℕ → Op E) (v : ℕ → E) (x : E) {j m : ℕ}
    (hj : j ≤ m) : force V (updateTerm v m x) j = force V v j := by
  refine sum_congr rfl ?_
  intro i hi
  rw [previous v x ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hj)]

theorem even_solution (h : Prepared L Z P Q X D B V) (hg : Propagates L P G X)
    (hu : u ∈ X) : ∃ v, EvenTerms P G X V u D v := by
  suffices he : ∀ m : ℕ, m ≤ D → ∃ v, EvenTerms P G X V u m v from he D le_rfl
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨fun _ ↦ u,rfl,?_,by simp⟩
    intro i hi
    exact ⟨hu,fun _ ↦ by omega⟩
  | succ m ih =>
    intro hd
    obtain ⟨v,hv⟩ := ih (by omega)
    obtain ⟨hx,hp,ho⟩ := force_next h hg hv hd
    let x := G (force V v m)
    have he : updateTerm v m x (m+1) = x := if_pos rfl
    refine ⟨updateTerm v m x,(previous _ _ (Nat.zero_le _)).trans hv.1,?_,?_⟩
    · intro i hi
      rcases lt_or_eq_of_le hi with hi|hi
      · rw [previous v x (show i ≤ m by omega)]
        exact hv.2.1 i (by omega)
      · rw [hi,he]
        exact ⟨hx,ho⟩
    · intro j hj
      rw [previous_force V v x (show j ≤ m by omega)]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hl|hl
      · rw [previous v x (show j+1 ≤ m by omega)]
        exact hv.2.2 j hl
      · rw [hl,he]
        exact ⟨rfl,hp⟩

theorem stencil_support (hl : Localized L Z X K) {j : ℕ} {T : Op E}
    (ht : Stencil L Z j T) {x : E} (hx : x ∈ X) : T x ∈ K := by
  induction ht with
  | zero => rw [LinearMap.zero_apply]; exact K.zero_mem
  | atom _ hA => exact hl _ _ hA x hx
  | add _ _ ha hb => exact K.add_mem ha hb
  | neg _ ha => exact K.neg_mem ha

theorem stencil_vanish {x : E} (hx : ∀ A ∈ L, A x = 0) {j : ℕ} {T : Op E}
    (ht : Stencil L Z j T) : T x = 0 := by
  induction ht with
  | zero => rfl
  | atom _ hA => rw [Module.End.mul_apply,hx _ hA,map_zero]
  | add _ _ ha hb => rw [LinearMap.add_apply,ha,hb,add_zero]
  | neg _ ha => rw [LinearMap.neg_apply,ha,neg_zero]

theorem mixed_remainder (h : Prepared L Z P Q X D B V) (hl : Localized L Z X K)
    (hv : EvenTerms P G X V u D v) {j : ℕ} (hj : j ≤ D) :
    mix B v j - v j ∈ K := by
  rw [mix,sum_range_succ,Nat.sub_self,h.1,Module.End.one_apply,add_sub_cancel_right]
  refine K.sum_mem ?_
  intro i hi
  have hi' := mem_range.mp hi
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (show j-i ≠ 0 by omega)
  rw [hd]
  exact stencil_support hl (h.2.2 d (by omega)).1 (hv.2.1 i (by omega)).1

theorem recovered (h : Prepared L Z P Q X D B V) (hl : Localized L Z X K)
    (hv : EvenTerms P G X V u D v) (hu : ∀ A ∈ L, A (P u) = 0)
    (hg : ∀ y ∈ K, G (P y) = y) {j : ℕ} (hj : j < D) :
    mix B v (j+1) = G (Q (mix B v j)) := by
  have hbr : B (j+1) (P (v 0)) = 0 := by
    rw [hv.1]
    exact stencil_vanish hu (h.2.2 j hj).1
  have he := intertwine h hj (fun i hi ↦ (hv.2.1 i (by omega)).1) hbr
    (fun i hi ↦ (hv.2.2 i (by omega)).2)
  have hx := hg _ (mixed_remainder h hl hv hj)
  rw [map_sub,map_sub,he,(hv.2.2 j hj).2,← (hv.2.2 j hj).1] at hx
  exact (by simpa using (congrArg (fun z ↦ z + v (j+1)) hx).symm)

def born (G Q : Op E) (u : E) : ℕ → E
  | 0 => u
  | n+1 => G (Q (born G Q u n))

theorem mixing (h : Prepared L Z P Q X D B V) (hl : Localized L Z X K)
    (hv : EvenTerms P G X V u D v) (hu : ∀ A ∈ L, A (P u) = 0)
    (hg : ∀ y ∈ K, G (P y) = y) {j : ℕ} (hj : j ≤ D) :
    mix B v j = born G Q u j := by
  induction j with
  | zero => simp [mix,born,h.1,hv.1]
  | succ j ih =>
    rw [recovered h hl hv hu hg hj,born,ih (by omega)]

#print axioms force_next
#print axioms previous
#print axioms previous_force
#print axioms even_solution
#print axioms stencil_support
#print axioms stencil_vanish
#print axioms mixed_remainder
#print axioms recovered
#print axioms mixing

end Helmholtz.Instability.OffAxis
end
