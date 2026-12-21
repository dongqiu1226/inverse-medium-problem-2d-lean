import Helmholtz.P1S6TransportOrder
import Helmholtz.P1S6Defect

/-! Lemma 6.3, lines 2513–2555. Class C. Polynomial control of the three composition errors. The hypotheses concern bounded sequences in the ordinary Weyl classes and do not include N or the transport coefficients. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
open Complex

def orderTwo (x : E × E) := 1+‖x.2‖^2
def orderMinusTwo (x : E × E) := (orderTwo x)⁻¹

variable (e : Fin 2 → E) (A : Op E F) (P D : CompOp E F)

def LeftEstimate :=
  ∀ r : ℕ, 0 < r → BilinearSequence orderTwo orderMinusTwo r (defect e A P r)

def RightEstimate :=
  ∀ r : ℕ, 0 < r → BilinearSequence orderMinusTwo orderTwo r (defect e A D r)

theorem left_error (H : LeftEstimate e A P) (i j l s : ℕ) :
    Rate (s+1) (fun x => defect e A P (s+1) x.h (input M.p j x) (input (M.T lee e i) l x)) :=
  pass_bilinear (w:=orderTwo) (v:=orderMinusTwo) M.p_order (M.T_order lee e i) j l
    (fun t a d c _ => defect_scale e A P (s+1) t a d c) (H _ (Nat.succ_pos _))

theorem right_error (H : RightEstimate e A D) (i j l s : ℕ) :
    Rate (s+1) (fun x => defect e A D (s+1) x.h (input (M.T lee e i) j x) (input M.p l x)) :=
  pass_bilinear (w:=orderMinusTwo) (v:=orderTwo) (M.T_order lee e i) M.p_order j l
    (fun t a d c _ => defect_scale e A D (s+1) t a d c) (H _ (Nat.succ_pos _))

theorem elliptic_error (H : RightEstimate e A D) (i j l s : ℕ) (hs : 0 < s) :
    Rate s (fun x => defect e A D s x.h (input (M.C e i) j x) (input M.p l x)) :=
  pass_bilinear (w:=orderMinusTwo) (v:=orderTwo) (M.C_bound e i) M.p_order j l
    (fun t a d c _ => defect_scale e A D s t a d c) (H _ hs)


#print axioms orderTwo
#print axioms orderMinusTwo
#print axioms LeftEstimate
#print axioms RightEstimate
#print axioms left_error
#print axioms right_error
#print axioms elliptic_error
end Model
end Helmholtz.Instability.P1Flow

