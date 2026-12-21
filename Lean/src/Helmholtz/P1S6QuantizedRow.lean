import Helmholtz.P1S6RowExpansion
import Helmholtz.P1S6ComplexRate

/-! Lemma 6.3, lines 2513–2555. Class C. Explicit remainder of each row and summation at order r. Choosing s=r−i suffices even for the scaled commutator. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
open Complex

variable (e : OrthonormalBasis (Fin 2) ℝ E) (A : Op E F) (P D : CompOp E F)

def residual (i s : ℕ) (x : Regime) : F :=
  (I/(x.h:ℂ)) • (defect e A P (s+1) x.h (input M.p 0 x) (input (M.T lee e i) 0 x) -
    defect e A D (s+1) x.h (input (M.T lee e i) 0 x) (input M.p 0 x)) +
    scale^i • defect e A D s x.h (input (M.C e i) 0 x) (input M.p 0 x)

def remainder (r : ℕ) (x : Regime) : F :=
  -∑ i ∈ Finset.range r, (x.h:ℂ)^i • M.residual lee e A P D i (r-i) x

theorem residual_rate (hl : LeftEstimate e A P) (hr : RightEstimate e A D)
    (i s : ℕ) (hs : 0 < s) : Rate s (M.residual lee e A P D i s) :=
  (rate_comm (M.left_error lee e A P hl i 0 0 s) (M.right_error lee e A D hr i 0 0 s)).add
    (rate_cmul (M.elliptic_error e A D hr i 0 0 s hs) _)

theorem remainder_rate (hl : LeftEstimate e A P) (hr : RightEstimate e A D)
    (r : ℕ) : Rate r (M.remainder lee e A P D r) := by
  apply Rate.neg
  apply Rate.sum (Finset.range r)
    (fun i x => (x.h:ℂ)^i • M.residual lee e A P D i (r-i) x)
  intro i hi
  have he := Finset.mem_range.mp hi
  have ht := rate_pow (M.residual_rate lee e A P D hl hr i (r-i) (by omega)) i
  rw [Nat.add_sub_of_le he.le] at ht
  exact ht

def flux (i : ℕ) (x : Regime) : F :=
  (I/(x.h:ℂ)) • (P x.h (input M.p 0 x) (input (M.T lee e i) 0 x) -
    D x.h (input (M.T lee e i) 0 x) (input M.p 0 x)) +
    scale^i • D x.h (input (M.C e i) 0 x) (input M.p 0 x)

def toComplex (a : Slice E) (x : E × E) := (a x : ℂ)

def incomingOp (i : ℕ) (x : Regime) : F :=
  A x.h (toComplex (input (M.R lee e i) 0 x))

def taylorRow (i s : ℕ) (x : Regime) (y : E × E) : ℂ :=
  (M.R lee e i x.N (pin x.b y) : ℂ) +
  ∑ j ∈ Finset.range s, (x.h:ℂ)^j * M.term lee e x.N (pin x.b y) i j

omit [IsScalarTower ℝ ℂ F] in
theorem row_exact (i s : ℕ) (x : Regime) :
    A x.h (M.taylorRow lee e i s x) =
      M.incomingOp lee e A i x + M.flux lee e P D i x - M.residual lee e A P D i s x := by
  have he : M.taylorRow lee e i s x =
      toComplex (input (M.R lee e i) 0 x) +
      ((I/(x.h:ℂ)) • (expand e (s+1) x.h (input M.p 0 x) (input (M.T lee e i) 0 x) -
        expand e (s+1) x.h (input (M.T lee e i) 0 x) (input M.p 0 x)) +
        scale^i • expand e s x.h (input (M.C e i) 0 x) (input M.p 0 x)) := by
    funext y
    rw [taylorRow,← M.row_expand lee e]
    rfl
  rw [he]
  simp only [incomingOp,flux,residual,defect,map_add,map_smul,map_sub,smul_sub]
  abel


#print axioms residual
#print axioms remainder
#print axioms residual_rate
#print axioms remainder_rate
#print axioms flux
#print axioms toComplex
#print axioms incomingOp
#print axioms taylorRow
#print axioms row_exact
end Model
end Helmholtz.Instability.P1Flow

