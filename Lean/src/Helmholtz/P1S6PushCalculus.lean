import Helmholtz.P1S6IncomingDifference

/-! Lemma 6.3, lines 2513–2555. Class C. Preservation of fixed-symbol estimates under contractive complex-linear action. In particular one set of L² calculus estimates suffices for all incident columns. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
open Complex

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]
  (L : F →L[ℂ] G) (e : Fin 2 → E) (A : Op E F) (P : CompOp E F)

def pushOp : Op E G := fun h => L.toLinearMap.comp (A h)

def pushPair : CompOp E G := fun h => LinearMap.mk₂ ℝ (fun a d => L (P h a d))
  (by intros;simp only [map_add,LinearMap.add_apply])
  (by intros;simp only [map_smul,LinearMap.smul_apply,L.map_smul_of_tower])
  (by intros;simp only [map_add])
  (by intros;simp only [map_smul,L.map_smul_of_tower])

omit [FiniteDimensional ℝ E] in
theorem push_defect (r : ℕ) (h : ℝ) (a d : Slice E) :
    defect e (pushOp L A) (pushPair L P) r h a d = L (defect e A P r h a d) := by
  rw [defect,defect,map_sub]
  rfl

omit [FiniteDimensional ℝ E] in
theorem push_bound (hL : ∀ v, ‖L v‖ ≤ ‖v‖) {r : ℕ} {w v : E × E → ℝ}
    (h : BilinearSequence w v r (defect e A P r)) :
    BilinearSequence w v r (defect e (pushOp L A) (pushPair L P) r) := by
  intro t ht ht' a d ha hd
  obtain ⟨C,hc⟩ := h t ht ht' a d ha hd
  exact ⟨C,hc.mono fun i hi => by rw [push_defect];exact (hL _).trans hi⟩

omit [FiniteDimensional ℝ E] in
theorem push_left (hL : ∀ v, ‖L v‖ ≤ ‖v‖) (h : LeftEstimate e A P) :
    LeftEstimate e (pushOp L A) (pushPair L P) :=
  fun r hr => push_bound L e A P hL (h r hr)

omit [FiniteDimensional ℝ E] in
theorem push_right (hL : ∀ v, ‖L v‖ ≤ ‖v‖) (h : RightEstimate e A P) :
    RightEstimate e (pushOp L A) (pushPair L P) :=
  fun r hr => push_bound L e A P hL (h r hr)

omit [FiniteDimensional ℝ E] in
theorem push_zero (hL : ∀ v, ‖L v‖ ≤ ‖v‖) (h : ZeroEstimate A) :
    ZeroEstimate (pushOp L A) := by
  intro t ht ht' a ha
  obtain ⟨C,hc⟩ := h t ht ht' a ha
  exact ⟨C,hc.mono fun i hi => (hL (realOp A (t i) (a i))).trans hi⟩

variable (u : OrthonormalBasis (Fin 2) ℝ E)

theorem push_incoming (r : ℕ) (x : Regime) (b : ℝ) :
    M.incomingAt lee u (pushOp L A) r x b = L (M.incomingAt lee u A r x b) := by
  rw [incomingAt,incomingAt,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  rfl


#print axioms pushOp
#print axioms pushPair
#print axioms push_defect
#print axioms push_bound
#print axioms push_left
#print axioms push_right
#print axioms push_zero
#print axioms push_incoming
end Model
end Helmholtz.Instability.P1Flow

