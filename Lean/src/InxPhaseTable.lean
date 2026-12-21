import InxRecursion

/-!
TeX 2425–2457, 2464–2478. The half-turn phase is an operator on
families, since c(k) is not a scalar constant across a band. It is
removed by conjugating the local source coordinates. Only a diagonal
trace, the first successor and successive homogeneous half turns are
used for the nonzero part of the transition table.
-/
noncomputable section
open Finset

namespace Helmholtz.Instability.PatchChain
open Helmholtz.Instability.OffAxis

variable {E W H : Type*} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup H] [Module ℂ H]
  {P : ℕ → E →ₗ[ℂ] W} {J : ℕ → W →ₗ[ℂ] E}
  {G Q : Op E} {C D U V : Op W} {m : ℕ} {u : E}

def normalizeP (D : Op W) (P : ℕ → E →ₗ[ℂ] W) (i : ℕ) := (D^i).comp (P i)
def normalizeJ (C : Op W) (J : ℕ → W →ₗ[ℂ] E) (i : ℕ) := (J i).comp (C^i)

theorem undo (h : ∀ x, D (C x)=x) (i : ℕ) (x : W) : (D^i) ((C^i) x) = x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ D,pow_succ' C,Module.End.mul_apply,Module.End.mul_apply,h,ih]

theorem move_through (h : ∀ x, U (C x) = C (U x)) (i : ℕ) (x : W) :
    U ((C^i) x) = (C^i) (U x) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply,h,ih]

theorem aggregate_invariant (σ : ℕ → ℂ) (h : ∀ x, C (D x)=x) :
    aggregate σ (normalizeP D P) (normalizeJ C J) m = aggregate σ P J m := by
  ext x
  simp only [aggregate,normalizeP,normalizeJ,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.comp_apply,undo h]

def Consecutive (m : ℕ) (C U V : Op W) (G : Op E)
    (P : ℕ → E →ₗ[ℂ] W) (J : ℕ → W →ₗ[ℂ] E) : Prop :=
  (∀ i < m, ∀ j < m, i < j → ∀ x : W, P i (G (J j x)) = 0) ∧
  (∀ i < m, ∀ x : W, P i (G (J i x)) = U x) ∧
  (∀ i, i+1 < m → ∀ x : W, P (i+1) (G (J i x)) = C (V x)) ∧
  ∀ j i : ℕ, j < i → i+1 < m → ∀ x : W,
    P (i+1) (G (J j x)) = C (P i (G (J j x)))

theorem strict_step (h : Consecutive m C U V G P J)
    (hv : ∀ x, V (C x) = C (V x)) {i j : ℕ} (hij : j < i) (hi : i < m) (x : W) :
    P i (G (J j ((C^j) x))) = (C^i) (V x) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [pow_succ' C i,Module.End.mul_apply]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hl|hl
    · rw [h.2.2.2 j i hl hi,ih hl (by omega)]
    · subst j
      rw [h.2.2.1 i hi,move_through hv]

theorem table (h : Consecutive m C U V G P J) (hinv : ∀ x, D (C x)=x)
    (hu : ∀ x, U (C x)=C (U x)) (hv : ∀ x, V (C x)=C (V x)) :
    Table (normalizeP D P) (normalizeJ C J) G U V m := by
  intro i hi j hj x
  simp only [normalizeP,normalizeJ,LinearMap.comp_apply]
  rcases lt_trichotomy j i with hl|he|hl
  · rw [strict_step h hv hl hi,undo hinv,transfer,if_pos hl]
  · subst j
    rw [h.2.1 _ hi,move_through hu,undo hinv]
    simp [transfer]
  · rw [h.1 _ hi _ hj hl,map_zero]
    simp [transfer,not_lt.mpr hl.le,ne_of_gt hl]

theorem initial_transport (hinv : ∀ x, D (C x)=x)
    (h : ∀ i, i+1 < m → P (i+1) u=C (P i u)) :
    ∀ i < m, normalizeP D P i u=P 0 u := by
  intro i hi
  have he : P i u = (C^i) (P 0 u) := by
    induction i with
    | zero => simp
    | succ i ih => rw [h i hi,pow_succ',Module.End.mul_apply,ih (by omega)]
  exact (congrArg (fun v ↦ (D^i) v) he).trans (undo hinv _ _)

theorem terminal_transport (O : E →ₗ[ℂ] H)
    (h : ∀ i, i+1 < m → ∀ x : W, O (J (i+1) (C x)) = O (J i x)) :
    ∀ i < m, ∀ x : W, O (normalizeJ C J i x) = O (J 0 x) := by
  intro i hi x
  simp only [normalizeJ,LinearMap.comp_apply]
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ',Module.End.mul_apply,h i hi,ih (by omega)]

#print axioms undo
#print axioms move_through
#print axioms aggregate_invariant
#print axioms strict_step
#print axioms table
#print axioms initial_transport
#print axioms terminal_transport

end Helmholtz.Instability.PatchChain
end
