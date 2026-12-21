import ScPositionShift

/-!
Lemma 4.2, equation (823). Compute the actual second
derivatives at the two ends of the kernel and its divergence
form commutator. All kernels here use the full Fourier integral.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


def outputLap (F : SpatialKernel) (x y : Plane) :=
  ∑ i : Coord, positionSlope (positionSlope F i) i x y

def inputLap (F : SpatialKernel) (x y : Plane) :=
  ∑ i : Coord, sourceSlope (sourceSlope F i) i x y

def leftDivergence (h : ℝ) (u w : Plane → ℝ) (F : SpatialKernel) (x y : Plane) :=
  -((h:ℂ)^2) * ((u x:ℂ)*outputLap F x y +
    (∑ i : Coord, (coefficientSlope u x i:ℂ)*positionSlope F i x y) + (w x:ℂ)*F x y)

def rightDivergence (h : ℝ) (u w : Plane → ℝ) (F : SpatialKernel) (x y : Plane) :=
  -((h:ℂ)^2) * ((u y:ℂ)*inputLap F x y +
    (∑ i : Coord, (coefficientSlope u y i:ℂ)*sourceSlope F i x y) + (w y:ℂ)*F x y)

def commKernel (h : ℝ) (u w : Plane → ℝ) (a : Phase → ℝ) (x y : Plane) :=
  (Complex.I/(h:ℂ)) * (leftDivergence h u w (leftPhase h a) x y -
    rightDivergence h u w (leftPhase h a) x y)

variable {a : Phase → ℝ} {h : ℝ}

theorem second_input (hh : 0 < h) (ha : Regular a) (x y : Plane) (i : Coord) :
    sourceSlope (sourceSlope (leftPhase h a) i) i x y =
      (Complex.I/(h:ℂ))^2 * leftPhase h (momentumSym (momentumSym a i) i) x y := by
  change deriv (fun t : ℝ ↦ sourceSlope (leftPhase h a) i x (y+t • axis i)) 0 = _
  simp_rw [incoming_derivative hh ha]
  rw [((incoming_rate hh (regular_momentum ha i) x y i).const_mul _).deriv]
  ring

theorem second_output (hh : 0 < h) (ha : Regular a) (x y : Plane) (i : Coord) :
    positionSlope (positionSlope (leftPhase h a) i) i x y =
      (Complex.I/(h:ℂ))^2 * leftPhase h (momentumSym (momentumSym a i) i) x y +
      2*(Complex.I/(h:ℂ))*leftPhase h (momentumSym (dxSym a i) i) x y +
      leftPhase h (dxSym (dxSym a i) i) x y := by
  change deriv (fun t : ℝ ↦ positionSlope (leftPhase h a) i (x+t • axis i) y) 0 = _
  simp_rw [outgoing_derivative hh ha]
  have hd : Regular (dxSym a i) := regular_step ha _
  have he := ((outgoing_rate hh (regular_momentum ha i) x y i).const_mul
    (Complex.I/(h:ℂ))).add (outgoing_rate hh hd x y i)
  erw [he.deriv,symbol_product_x ha]
  ring

theorem kinetic_input (hh : 0 < h) (ha : Regular a) (x y : Plane) :
    inputLap (leftPhase h a) x y =
      (Complex.I/(h:ℂ))^2 * leftPhase h (lapSym a) x y := by
  unfold inputLap
  simp_rw [second_input hh ha]
  rw [Fin.sum_univ_two,kinetic_sum ha,mul_add]

theorem kinetic_output (hh : 0 < h) (ha : Regular a) (x y : Plane) :
    outputLap (leftPhase h a) x y =
      (Complex.I/(h:ℂ))^2 * leftPhase h (lapSym a) x y +
      ∑ i : Coord, (2*(Complex.I/(h:ℂ))*leftPhase h (momentumSym (dxSym a i) i) x y +
        leftPhase h (dxSym (dxSym a i) i) x y) := by
  unfold outputLap
  simp_rw [second_output hh ha]
  rw [Fin.sum_univ_two,Fin.sum_univ_two,kinetic_sum ha]
  ring

#print axioms second_input
#print axioms second_output
#print axioms kinetic_input
#print axioms kinetic_output

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
