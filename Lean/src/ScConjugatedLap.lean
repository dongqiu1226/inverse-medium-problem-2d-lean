import ScPhysicalCommutator

/-!
Lemma 4.2, line 828. Product rule at either endpoint of
an integral kernel. The normalization of u=b² and w=bΔb
is deduced from the conjugated Laplacian, including the
first-order term at each of the two endpoints.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ContDiff
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Concentration.Virial


def scalarRate (u : Plane → ℂ) (i : Coord) (x : Plane) :=
  deriv (fun t : ℝ ↦ u (x+t • axis i)) 0

def alongC2 (u : Plane → ℂ) (i : Coord) : Prop :=
  (∀ x : Plane, HasDerivAt (fun t : ℝ ↦ u (x+t • axis i)) (scalarRate u i x) 0) ∧
  ∀ x : Plane, HasDerivAt (fun t : ℝ ↦ scalarRate u i (x+t • axis i))
    (scalarRate (scalarRate u i) i x) 0

def multiplyWave (b : Plane → ℝ) (u : Plane → ℂ) (x : Plane) := (b x:ℂ)*u x

variable {b m : Plane → ℝ} {u : Plane → ℂ} {i : Coord}
variable {h : ℝ} {a : Phase → ℝ}

theorem complex_axis (hb : ContDiff ℝ ∞ b) (i : Coord) (x : Plane) :
    HasDerivAt (fun t : ℝ ↦ (b (x+t • axis i):ℂ)) (firstAlong b i x:ℂ) 0 :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) (axis_has_deriv hb x i)

theorem first_multiply (hb : ContDiff ℝ ∞ b) (hu : alongC2 u i) (x : Plane) :
    scalarRate (multiplyWave b u) i x =
      (firstAlong b i x:ℂ)*u x + (b x:ℂ)*scalarRate u i x := by
  simpa only [zero_smul,add_zero,scalarRate,multiplyWave] using!
    ((complex_axis hb i x).mul (hu.1 x)).deriv

theorem second_multiply (hb : ContDiff ℝ ∞ b) (hu : alongC2 u i) (x : Plane) :
    scalarRate (scalarRate (multiplyWave b u) i) i x =
      (secondAlong b i i x:ℂ)*u x +
      2*(firstAlong b i x:ℂ)*scalarRate u i x +
      (b x:ℂ)*scalarRate (scalarRate u i) i x := by
  have h₁ := (complex_axis (axial_step hb i) i x).mul (hu.1 x)
  have h₂ := (complex_axis hb i x).mul (hu.2 x)
  have he := (h₁.add h₂).deriv
  change deriv (fun t : ℝ ↦ scalarRate (multiplyWave b u) i (x+t • axis i)) 0 = _
  simp_rw [first_multiply hb hu]
  simp only [zero_smul,add_zero] at he
  erw [he]
  unfold secondAlong
  ring

theorem along_left (hh : 0 < h) (ha : Regular a) (y : Plane) (i : Coord) :
    alongC2 (fun x ↦ leftPhase h a x y) i := by
  refine ⟨fun x ↦ (outgoing_rate hh ha x y i).differentiableAt.hasDerivAt,?_⟩
  intro x
  have hd : Regular (dxSym a i) := regular_step ha _
  have he := ((outgoing_rate hh (regular_momentum ha i) x y i).const_mul
    (Complex.I/(h:ℂ))).add (outgoing_rate hh hd x y i)
  apply DifferentiableAt.hasDerivAt
  change DifferentiableAt ℝ (fun t : ℝ ↦ positionSlope (leftPhase h a) i (x+t • axis i) y) 0
  simp_rw [outgoing_derivative hh ha]
  exact he.differentiableAt

theorem along_right (hh : 0 < h) (ha : Regular a) (x : Plane) (i : Coord) :
    alongC2 (leftPhase h a x) i := by
  refine ⟨fun y ↦ (incoming_rate hh ha x y i).differentiableAt.hasDerivAt,?_⟩
  intro y
  apply DifferentiableAt.hasDerivAt
  change DifferentiableAt ℝ (fun t : ℝ ↦ sourceSlope (leftPhase h a) i x (y+t • axis i)) 0
  simp_rw [incoming_derivative hh ha]
  exact ((incoming_rate hh (regular_momentum ha i) x y i).const_mul _).differentiableAt


def conjugatedLap (h : ℝ) (b : Plane → ℝ) (u : Plane → ℂ) (x : Plane) :=
  -((h:ℂ)^2)*(b x:ℂ) *
    ∑ i : Coord, scalarRate (scalarRate (multiplyWave b u) i) i x

theorem conjugation_formula (hm : ContDiff ℝ ∞ m) (hp : ∀ x, 0 < m x)
    (hu : ∀ i, alongC2 u i) (x : Plane) (h : ℝ) :
    conjugatedLap h (rootReciprocal m) u x =
      -((h:ℂ)^2) * ((principalCoeff m x:ℂ) *
        (∑ i : Coord, scalarRate (scalarRate u i) i x) +
        (∑ i : Coord, (coefficientSlope (principalCoeff m) x i:ℂ)*scalarRate u i x) +
        (conjugatePotential m x:ℂ)*u x) := by
  have hb := reciprocal_smooth hm hp
  have he (i : Coord) : coefficientSlope (principalCoeff m) x i =
      2*rootReciprocal m x*firstAlong (rootReciprocal m) i x := by
    rw [reciprocal_square hp]
    exact square_first hb i x
  unfold conjugatedLap conjugatePotential
  simp_rw [Fin.sum_univ_two,second_multiply hb (hu 0),second_multiply hb (hu 1),he,
    reciprocal_square hp]
  push_cast
  ring

theorem conjugated_output (hm : ContDiff ℝ ∞ m) (hp : ∀ x, 0 < m x)
    (hh : 0 < h) (ha : Regular a) (x y : Plane) :
    conjugatedLap h (rootReciprocal m) (fun z ↦ leftPhase h a z y) x =
      leftDivergence h (principalCoeff m) (conjugatePotential m) (leftPhase h a) x y :=
  conjugation_formula hm hp (along_left hh ha y) x h

theorem conjugated_input (hm : ContDiff ℝ ∞ m) (hp : ∀ x, 0 < m x)
    (hh : 0 < h) (ha : Regular a) (x y : Plane) :
    conjugatedLap h (rootReciprocal m) (leftPhase h a x) y =
      rightDivergence h (principalCoeff m) (conjugatePotential m) (leftPhase h a) x y :=
  conjugation_formula hm hp (along_right hh ha x) y h

#print axioms complex_axis
#print axioms first_multiply
#print axioms second_multiply
#print axioms along_left
#print axioms along_right
#print axioms conjugation_formula
#print axioms conjugated_output
#print axioms conjugated_input

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
