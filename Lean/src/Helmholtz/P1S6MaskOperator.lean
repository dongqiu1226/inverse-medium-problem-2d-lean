import Helmholtz.P1S6IncomingDifference
import Helmholtz.P1S6MomentumMask

/-! Lemma 6.3, lines 2513–2555. Class C. Complex extension of a momentum mask and the two masked products. Only the negative-order factor needs to be cut in compositions with a differential operator. -/
noncomputable section
open scoped ContDiff
open Set
namespace Helmholtz.Instability.P1Flow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Model
variable (M : Model E) (lee : LeeFlow (Phase E))

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
open Complex

open Cutoff
variable (K : Mask E)

def extendMask (h : ℝ) : CSlice E →ₗ[ℂ] CSlice E where
  toFun f := fun x => (K h (fun z => (f z).re) x : ℂ) + (K h (fun z => (f z).im) x : ℂ)*I
  map_add' f g := by
    have ha : (fun z => ((f+g) z).re) = (fun z => (f z).re) + (fun z => (g z).re) := rfl
    have hb : (fun z => ((f+g) z).im) = (fun z => (f z).im) + (fun z => (g z).im) := rfl
    funext x
    rw [ha,hb,map_add,map_add]
    simp only [Pi.add_apply,Complex.ofReal_add]
    ring
  map_smul' c f := by
    have ha : (fun z => ((c • f) z).re) = c.re • (fun z => (f z).re) -
        c.im • (fun z => (f z).im) := rfl
    have hb : (fun z => ((c • f) z).im) = c.re • (fun z => (f z).im) +
        c.im • (fun z => (f z).re) := rfl
    funext x
    rw [ha,hb,map_sub,map_add,map_smul,map_smul,map_smul,map_smul]
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [NormedAddCommGroup E] in
theorem extend_real (h : ℝ) (a : Slice E) :
    extendMask K h (toComplex a) = toComplex (K h a) := by
  funext x
  change (K h a x : ℂ) + (K h 0 x : ℂ)*I = _
  simp [toComplex]

def cutOp (A : Op E F) : Op E F := fun h => (A h).comp (extendMask K h)

def cutLeft (P : CompOp E F) : CompOp E F := fun h =>
  LinearMap.mk₂ ℝ (fun a d => P h a (K h d))
    (by intros;simp) (by intros;simp) (by intros;simp) (by intros;simp)

def cutRight (P : CompOp E F) : CompOp E F := fun h => (P h).comp (K h)


#print axioms extendMask
#print axioms extend_real
#print axioms cutOp
#print axioms cutLeft
#print axioms cutRight
end Model
end Helmholtz.Instability.P1Flow

