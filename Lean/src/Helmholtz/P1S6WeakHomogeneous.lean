import Helmholtz.P1S6IncomingDifference

/-! Lemma 6.3, lines 2513–2555. Class C. The two orders of composition are evaluated only on solutions and on the localized T-images. No boundedness of the differential operator on all of L² is imposed. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

variable {V H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
open Complex Difference

abbrev Act (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] := V →L[ℂ] V
variable (e : OrthonormalBasis (Fin 2) ℝ E) (A : Op E (Act V)) (P D : CompOp E (Act V))

def localT (i : ℕ) (x : Regime) := realOp A x.h (input (M.T lee e i) 0 x)
def localC (i : ℕ) (x : Regime) := realOp A x.h (input (M.C e i) 0 x)

theorem flux_single (x : Regime) (i : ℕ) (Y : V → V) (v : V)
    (hy : Y v = 0)
    (hpt : P x.h (input M.p 0 x) (input (M.T lee e i) 0 x) v =
      Y (M.localT lee e A i x v))
    (htp : D x.h (input (M.T lee e i) 0 x) (input M.p 0 x) v =
      M.localT lee e A i x (Y v))
    (hcp : D x.h (input (M.C e i) 0 x) (input M.p 0 x) v =
      M.localC e A i x (Y v)) :
    M.flux lee e P D i x v = (I/(x.h:ℂ)) • Y (M.localT lee e A i x v) := by
  simp only [flux,_root_.add_apply,_root_.sub_apply,
    _root_.smul_apply,hpt,htp,hcp,hy,map_zero,sub_zero,smul_zero,add_zero]

theorem flux_zero (pair : V →L[ℝ] V →L[ℝ] H) (x : Regime) (r : ℕ) (Y : V → V) (v : V)
    (hy : Y v = 0)
    (hpt : ∀ i < r, P x.h (input M.p 0 x) (input (M.T lee e i) 0 x) v =
      Y (M.localT lee e A i x v))
    (htp : ∀ i < r, D x.h (input (M.T lee e i) 0 x) (input M.p 0 x) v =
      M.localT lee e A i x (Y v))
    (hcp : ∀ i < r, D x.h (input (M.C e i) 0 x) (input M.p 0 x) v =
      M.localC e A i x (Y v))
    (green : ∀ i < r, ∀ z : ℂ, pair v (z • Y (M.localT lee e A i x v)) =
      pair (Y v) (z • M.localT lee e A i x v)) :
    pair v (M.fluxSum lee e P D r x v) = 0 := by
  rw [fluxSum,_root_.sum_apply,map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [_root_.smul_apply,M.flux_single lee e A P D x i Y v hy
    (hpt i hi') (htp i hi') (hcp i hi'),smul_smul,green i hi',hy,map_zero]
  rfl


#print axioms Act
#print axioms localT
#print axioms localC
#print axioms flux_single
#print axioms flux_zero
end Model
end Helmholtz.Instability.P1Flow

