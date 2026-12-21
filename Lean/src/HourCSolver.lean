import HourCPhase

/-!
Lift the symbol calculation to the modal table without choosing a
solution of a commutator equation. The chart extraction is used only
on unmodulated local operators. Its error is tested on the off-axis
class, separately from the two left-calculus errors.
-/
noncomputable section
namespace Helmholtz.Instability.RealWindow
open P1Off

variable {J : ℕ} {Y : Type} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {D : Algebra J Y X} {E : Channel J Y X} {L : Flow D E}
  {S I : Type*} [AddCommGroup S] [Module ℝ S]
  {p : OffAxis.Jets S I} {c R : ℝ}

structure Calculus (L : Flow D E) (hp : OffAxis.Chart p c R) where
  positive : 0 < c
  patch : Patch D E
  Q : Quantization J Y X S
  T : Step J Y S
  U : Step J Y S
  tameT : StableStep p T
  tameU : StableStep p U
  rep : Point J Y → Op X → S
  zero : ∀ w, rep w 0 = 0
  extract : ∀ l A, D.localOp l A → Size p l 0 (fun w => rep w (A w))
  represent : ∀ l A, D.localOp l A → ∀ m v, L.field m v →
    Rapid (fun w => Q w (rep w (A w)) (v w) - A w (v w))
  applyQ : ∀ l f, Size p l 0 f → D.localOp l (fun w => Q w (f w))
  kernel : KernelBound p L.cost Q
  norm : ∀ m v, L.field m v → Estimate m 0 v
  range : ∀ w f x, Q w f x ∈ patch.smooth w
  away : ∀ l f, Size p l 0 f → Rapid (fun w => Q w (f w) (E.P w (E.u w)))
  vertical : ∀ l f, Size p l 0 f → ∀ m v, L.field m v → Rapid (dyError patch hp Q T f v)
  unshifted : ∀ l f, Size p l 0 f → ∀ m v, L.field m v → Rapid (commError E Q U f v)

variable {hp : OffAxis.Chart p c R} (K : Calculus L hp)

def encoded (a : ℤ) (A : Operators J Y X) (w : Point J Y) :=
  K.rep w (shifted D (-a) A w)

def trial (s : ℕ) (a : ℤ) (A : Operators J Y X) (w : Point J Y) :=
  packet hp K.positive (remainder a K.T K.U) a w (encoded K a A w) s

def solver (s : ℕ) : Solver J Y X := fun w a A =>
  (D.Z a w).comp (K.Q w (w.μ⁻¹ • packet hp K.positive (remainder a K.T K.U) a w
    (K.rep w ((D.Z (-a) w).comp A)) s))

theorem solver_zero (s : ℕ) (w : Point J Y) (a : ℤ) : solver K s w a 0 = 0 := by
  rw [solver,LinearMap.comp_zero,K.zero,packet_zero,smul_zero,map_zero,LinearMap.comp_zero]

theorem solver_eq (s : ℕ) (a : ℤ) (A : Operators J Y X) :
    (fun w => solver K s w a (A w)) = oscillatory D K.Q a (rescaled (trial K s a A)) := rfl

theorem trial_bounds (s : ℕ) {a : ℤ} (ha : a ≠ 0) {l : ℕ} {A : Operators J Y X}
    (hA : HasMode D a l A) :
    Size p l 0 (trial K s a A) ∧ Size p (l+J) 0 (rescaled (trial K s a A)) ∧
    Size p l s (fun w => encoded K a A w - combined hp K.T K.U a (trial K s a A) w) :=
  parametrix hp K.positive (first_order K.tameT K.tameU a) ha
    (K.extract l (shifted D (-a) A) hA) s

theorem solver_order (s : ℕ) : BoundedSolver D (solver K s) := by
  intro a ha l A hA
  rw [solver_eq]
  exact has_shift D (K.applyQ _ _ (trial_bounds K s ha hA).2.1) a

theorem solver_compact (s : ℕ) (a : ℤ) (A : Operators J Y X) :
    CompactOutput E (fun w => solver K s w a (A w)) := by
  rw [solver_eq]
  refine ⟨0,?_⟩
  intro w _ x
  have hh := K.patch.modulate w a _ (K.range w (rescaled (trial K s a A) w) x)
  exact ⟨K.patch.outgoing _ _ hh,K.patch.testing _ _ hh⟩

theorem solver_cut (s : ℕ) {a : ℤ} (ha : a ≠ 0) {l : ℕ} {A : Operators J Y X}
    (hA : HasMode D a l A) :
    Rapid (fun w => solver K s w a (A w) (E.P w (E.u w))) := by
  have h := K.away _ _ (trial_bounds K s ha hA).2.1
  exact h.dominated (fun w => K.patch.bounded w a _)

theorem representation {a : ℤ} {l : ℕ} {A : Operators J Y X}
    (hA : HasMode D a l A) {m : ℕ} {v : Point J Y → X} (hv : L.field m v) :
    Rapid (fun w => oscillatory D K.Q a (encoded K a A) w (v w) - A w (v w)) := by
  have h := K.represent l (shifted D (-a) A) hA m v hv
  have hh : Rapid (fun w => D.Z a w
      (K.Q w (encoded K a A w) (v w) - shifted D (-a) A w (v w))) :=
    h.dominated (fun w => K.patch.bounded w a _)
  refine hh.congr ⟨0,?_⟩
  intro w _
  rw [map_sub]
  have he : D.Z a w (shifted D (-a) A w (v w)) = A w (v w) := by
    change shifted D a (shifted D (-a) A) w (v w) = _
    rw [shifted_shifted,add_neg_cancel,shifted_zero]
  rw [he]
  rfl

theorem bracket_error {a : ℤ} {l : ℕ} {f : Point J Y → S} (hf : Size p l 0 f)
    {m : ℕ} {v : Point J Y → X} (hv : L.field m v) :
    let B := oscillatory D K.Q a (rescaled f)
    Rapid (fun w => E.P w (B w (v w)) - B w (E.P w (v w)) -
      oscillatory D K.Q a (combined hp K.T K.U a f) w (v w)) := by
  intro B
  have h := ((K.vertical _ _ hf _ _ hv).const (2*(a:ℝ))).add
    (K.unshifted _ _ hf _ _ hv).unscale
  apply h.dominated
  intro w
  rw [show E.P w (B w (v w)) - B w (E.P w (v w)) -
      oscillatory D K.Q a (combined hp K.T K.U a f) w (v w) = _ from
    K.patch.ident hp K.Q K.T K.U a f v w (K.range w _ _)]
  exact K.patch.bounded w a _

set_option maxHeartbeats 1000000 in
theorem solver_estimates (s : ℕ) : ModeEstimates D E L (solver K s) s := by
  intro a ha l A hA
  refine ⟨solver_compact K s a A,solver_cut K s ha hA,?_⟩
  intro m v hv
  obtain ⟨hf,_,he⟩ := trial_bounds K s ha hA
  let f := trial K s a A
  let u := encoded K a A
  let g := combined hp K.T K.U a f
  have hz : Estimate (l+m+L.cost) s (fun w =>
      D.Z a w (K.Q w (u w - g w) (v w))) :=
    (transfer K.kernel he (K.norm m v hv)).dominated (fun w => K.patch.bounded w a _)
  have hr := (bracket_error K (a := a) hf hv).add (representation K hA hv)
  refine (((hr s).weaken (Nat.zero_le (l+m+L.cost))).add hz.neg).congr ⟨0,?_⟩
  intro w _
  rw [map_sub,LinearMap.sub_apply,map_sub]
  let B := oscillatory D K.Q a (rescaled f)
  change (E.P w (B w (v w)) - B w (E.P w (v w)) - oscillatory D K.Q a g w (v w) +
    (oscillatory D K.Q a u w (v w) - A w (v w))) +
    -(oscillatory D K.Q a u w (v w) - oscillatory D K.Q a g w (v w)) =
    E.P w (B w (v w)) - B w (E.P w (v w)) - A w (v w)
  abel

#print axioms solver_zero
#print axioms solver_order
#print axioms solver_estimates
end Helmholtz.Instability.RealWindow
end
