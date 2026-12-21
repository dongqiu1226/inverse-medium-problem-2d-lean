import HourCStaticCharge

noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Principal Helmholtz.P1S4TubeOps Helmholtz.P1S4Propagate
open Helmholtz.P1S4Global Helmholtz.P1S4Selection Helmholtz.P1S4Resolvent
open Helmholtz.P1S4Calculus Helmholtz.P1S4Mean Helmholtz.P1S4Test
open Helmholtz.P1S4Profile Helmholtz.P1S4Exterior
open scoped InnerProduct ContDiff
namespace Helmholtz.StaticConstruction

variable {m : ℝ → Plane → ℝ} {a : Plane → ℝ} {σ : ℕ → ℝ} {K : Set Pair}
    {u w : Kernel} {B D : ℝ → Op} {χ : ℝ → ℝ} {p : Program χ}
    {T ε d b R h E t s v : ℝ} {N i : ℕ} {U : Set ℝ}


/-!
No time parameter or trajectory enters a static symbol family.
The index space is fixed for convenience. All derivatives in the
product formulas below are ordinary phase-space derivatives.
-/
abbrev Index := Param × ℝ

structure StaticTest where
  raw : Index → Pair → ℝ
  flipped : Bool
  K : Set Index
  compact : IsCompact K
  smooth : ContDiff ℝ ∞ (Function.uncurry raw)
  finite : ∃ R : ℝ, ∀ y ∈ K, Limited R (raw y)

def Family.freeze (A : Family) : StaticTest where
  raw y := A.raw y.1 y.2
  flipped := A.complement
  K := A.parameters ×ˢ A.times
  compact := A.compact.prod A.interval
  smooth := A.smooth
  finite := A.uniform_support

def mixedTrace (f : Pair → ℝ) (z : Pair) :=
  ∑ i : Fin 2, let e : Plane := EuclideanSpace.single i 1; fderiv ℝ (fun w => fderiv ℝ f w (0,e)) z (e,0)

namespace StaticTest
variable (A : StaticTest) (y : Index)

def value (z : Pair) := if A.flipped then 1-A.raw y z else A.raw y z
def operatorAt (h : ℝ) := if A.flipped then (1:Op)-action h (A.raw y) else action h (A.raw y)
def squareAt (z : Pair) := A.value y z ^ 2
def shift (z : Pair) := A.squareAt y z - if A.flipped then 1 else 0

def horizontal (V : Pair → Pair) (z : Pair) :=
  fderiv ℝ (A.squareAt y) z ((V z).1,0)

def vertical (V : Pair → Pair) (z : Pair) :=
  fderiv ℝ (A.squareAt y) z (0,(V z).2)

/-- The common pointwise part through first order. The conjugated
Laplacian and the Gram of a real test have vanishing Weyl subprincipal
symbol. In left coordinates the change of convention contributes
−ih/2 times the mixed trace for each factor. The constant exterior
part is taken out before quantization. -/
def common (h : ℝ) (Q : Op) (q : Pair → ℝ) :=
  (if A.flipped then Q else 0) + action h (q * A.shift y) -
    Complex.I • ((h/2 : ℝ) • action h
      (mixedTrace q * A.shift y + q * mixedTrace (A.shift y)))

end StaticTest

theorem Family.frozen_derivative (A : Family) (θ : Param) (s : ℝ) (z V : Pair) :
    fderiv ℝ (A.freeze.squareAt (θ,s)) z V = fderiv ℝ (A.square θ) (s,z) (0,V) := by
  let L := ContinuousLinearMap.inr ℝ ℝ Pair
  have hh : HasFDerivAt (fun w : Pair => (s,w)) L z :=
    (hasFDerivAt_const s z).prodMk (hasFDerivAt_id z)
  have hd := ((A.square_smooth θ).differentiable (by simp) (s,z)).hasFDerivAt.comp z hh
  exact congrArg (fun T : Pair →L[ℝ] ℝ => T V) hd.fderiv

theorem Family.horizontal (A : Family) (θ : Param) (s : ℝ) (V : Pair → Pair) :
    A.freeze.horizontal (θ,s) V = A.xPart θ s V :=
  funext fun z => A.frozen_derivative θ s z ((V z).1,0)

theorem Family.vertical (A : Family) (θ : Param) (s : ℝ) (V : Pair → Pair) :
    A.freeze.vertical (θ,s) V = A.pPart θ s V :=
  funext fun z => A.frozen_derivative θ s z (0,(V z).2)

#print axioms Family.horizontal
#print axioms Family.vertical
end Helmholtz.StaticConstruction
end
