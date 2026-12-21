import Helmholtz.P1S6WeylPrincipal

/-! Lemma 6.3, lines 2513–2555. Class C. The kinetic part of the principal symbol is quadratic and contributes nothing from order three on. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

def kineticLinear (v : Phase E) : Phase E →L[ℝ] ℝ :=
  (2:ℝ) • (innerSL ℝ (mom v)).comp mom

omit [FiniteDimensional ℝ E] in
theorem kinetic_first (v : Phase E) : word [v] square = kineticLinear v := by
  funext x
  have h := (mom (E:=E)).hasFDerivAt (x:=x) |>.norm_sq
  change fderiv ℝ (fun y : Phase E => ‖mom y‖^2) x v = _
  rw [h.fderiv]
  simp [kineticLinear,two_smul,real_inner_comm (x:=mom v)]

omit [FiniteDimensional ℝ E] in
theorem kinetic_second (v w : Phase E) :
    word [v,w] square = fun _ => kineticLinear w v := by
  funext x
  rw [word,kinetic_first]
  dsimp only
  rw [(kineticLinear w).hasFDerivAt.fderiv]

omit [FiniteDimensional ℝ E] in
theorem kinetic_vanish (l : List (Phase E)) (hl : 3 ≤ l.length) :
    word l square = 0 := by
  induction l with
  | nil => simp at hl
  | cons v l ih =>
    rw [List.length_cons] at hl
    rcases le_or_gt 3 l.length with h|h
    · rw [word,ih h]
      funext x
      simp
    obtain ⟨u,w,rfl⟩ := List.length_eq_two.mp (show l.length = 2 by omega)
    rw [word,kinetic_second]
    funext x
    simp

variable (e : Fin 2 → E) {n : ℕ} {N : ℝ}

omit [FiniteDimensional ℝ E] in
theorem pure_position (hn : 1 ≤ N) (hj : 0 < n) (v : Fin n → Fin 2) :
    word (coordinateWord e v) (M.p N) = -word (coordinateWord e v) (M.index N) := by
  have h : (fun _ : Fin n => false) ≠ (fun _ => true) := by
    intro he
    have h' : false = true := congrFun he ⟨0,hj⟩
    contradiction
  have hq := dirs_square e _ v h
  rw [dirs_false] at hq
  change word _ (square - M.index N) = _
  rw [word_sub square_smooth (M.moderate_index.smooth N hn),hq,zero_sub]

omit [FiniteDimensional ℝ E] in
theorem pure_frequency (hn : 1 ≤ N) (hj : 0 < n) (v : Fin n → Fin 2) :
    word (frequencyWord e v) (M.p N) = word (frequencyWord e v) square := by
  have h : (fun _ : Fin n => true) ≠ (fun _ => false) := by
    intro he
    have h' : true = false := congrFun he ⟨0,hj⟩
    contradiction
  have hq := M.dirs_index e hn _ v h
  rw [dirs_true] at hq
  change word _ (square - M.index N) = _
  rw [word_sub square_smooth (M.moderate_index.smooth N hn),hq,sub_zero]

#print axioms kineticLinear
#print axioms kinetic_first
#print axioms kinetic_second
#print axioms kinetic_vanish
#print axioms pure_position
#print axioms pure_frequency
end Model
end Helmholtz.Instability.P1Flow

