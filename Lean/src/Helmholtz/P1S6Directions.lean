import Helmholtz.P1S6WordCalculus
import Helmholtz.P1S6EllipticProduct

/-! Lemma 6.3, lines 2513–2555. Class C. Mixed derivatives of p vanish identically. No momentum truncation is made. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

variable (e : Fin 2 → E) {n : ℕ}

def dirs (s : Fin n → Bool) (v : Fin n → Fin 2) : List (Phase E) :=
  List.ofFn fun i => if s i then ((0:E), e (v i), (0:ℝ)) else (e (v i), (0:E), (0:ℝ))

def noPos : Phase E →L[ℝ] Phase E :=
  (0 : Phase E →L[ℝ] E).prod (mom.prod par)

def noMom : Phase E →L[ℝ] Phase E :=
  pos.prod ((0 : Phase E →L[ℝ] E).prod par)

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem dirs_true (v : Fin n → Fin 2) : dirs e (fun _ => true) v = frequencyWord e v := by
  simp [dirs,frequencyWord]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem dirs_false (v : Fin n → Fin 2) : dirs e (fun _ => false) v = coordinateWord e v := by
  simp [dirs,coordinateWord]

omit [FiniteDimensional ℝ E] in
theorem dirs_square (s : Fin n → Bool) (v : Fin n → Fin 2) (hs : s ≠ fun _ => true) :
    word (dirs e s v) square = 0 := by
  have hh : ∃ i, s i = false := by
    by_contra! h
    exact hs (funext fun i => by simpa using h i)
  obtain ⟨i,hi⟩ := hh
  have hv : (e (v i),(0:E),(0:ℝ)) ∈ dirs e s v := by
    exact List.mem_ofFn.mpr ⟨i,by simp [hi]⟩
  exact word_ignored square_smooth noPos rfl _ hv rfl

omit [FiniteDimensional ℝ E] in
theorem dirs_index {N : ℝ} (hn : 1 ≤ N)
    (s : Fin n → Bool) (v : Fin n → Fin 2) (hs : s ≠ fun _ => false) :
    word (dirs e s v) (M.index N) = 0 := by
  have hh : ∃ i, s i = true := by
    by_contra! h
    exact hs (funext fun i => by simpa using h i)
  obtain ⟨i,hi⟩ := hh
  have hv : ((0:E),e (v i),(0:ℝ)) ∈ dirs e s v := by
    exact List.mem_ofFn.mpr ⟨i,by simp [hi]⟩
  exact word_ignored (M.moderate_index.smooth N hn) noMom rfl _ hv rfl

omit [FiniteDimensional ℝ E] in
theorem mixed_p {N : ℝ} (hn : 1 ≤ N)
    (s : Fin n → Bool) (v : Fin n → Fin 2) (hs : s ≠ fun _ => true)
    (ht : s ≠ fun _ => false) :
    word (dirs e s v) (M.p N) = 0 := by
  change word _ (square - M.index N) = 0
  rw [word_sub square_smooth (M.moderate_index.smooth N hn),
    dirs_square e s v hs,M.dirs_index e hn s v ht,sub_zero]

#print axioms dirs
#print axioms noPos
#print axioms noMom
#print axioms dirs_true
#print axioms dirs_false
#print axioms dirs_square
#print axioms dirs_index
#print axioms mixed_p
end Model
end Helmholtz.Instability.P1Flow

