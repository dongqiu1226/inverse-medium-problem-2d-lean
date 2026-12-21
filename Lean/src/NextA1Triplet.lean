import NextA1Chain
import NextA3Miss
import HourAUniform

/-! Time-dependent phase boxes. Each propagator uses its own coefficient
and the underlying symbols may reach zero momentum. Only the common
output point must have positive reference energy. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early

open Set Filter Topology MeasureTheory
open Helmholtz.P1Path Helmholtz.Interfaces
open Helmholtz.P1S4Reference Helmholtz.P1S4Budget Helmholtz.P1S4Actual
open Helmholtz.P1S4Moving Helmholtz.P1S4Profile Helmholtz.P1S4RawProp
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.P1S4Mask (input middle mask)
open scoped Real

structure RayLeg (m : ℝ → Plane → ℝ) (r : ℝ) where
  start : Phase
  stop : Phase
  b : Symbol
  c : Symbol
  χ : ℝ → ℝ
  out : Pure b
  incoming : Pure c
  energy : Profile χ
  beginNear : near c start r
  endNear : near b stop r

variable {m n : ℝ → Plane → ℝ} {Z : Set Phase} {r : ℝ}

def RayLeg.W (L : RayLeg m r) := physical m L.b L.c L.χ
theorem RayLeg.joint (L : RayLeg m r) (hm : Smoothing m) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Joint L.W h :=
  Late.mixed_joint hm L.out L.incoming L.energy

structure Triplet (m n : ℝ → Plane → ℝ) (Z : Set Phase) (r : ℝ) where
  z : Phase
  active : z ∈ Z
  first : RayLeg m r
  second : RayLeg m r
  third : RayLeg n r
  output₁ : dist first.start z ≤ r
  output₂ : dist third.start z ≤ r

namespace Triplet
variable (K : Triplet m n Z r)

def term (h : ℝ) (x : Plane) (t : Times) (A : ℂ) (q v : Plane → ℂ) :=
  A * P1S4Integral.term (side K.first.W h (-t 0) x) (side K.third.W h (-t 2) x)
    (hub K.second.W h (t 1)) q v

def ends : Ends :=
  ![K.first.start, K.first.stop, K.second.start, K.second.stop, K.third.start, K.third.stop]

def value (hr : 0 < r) (h : ℝ) (x : Plane) (t : Times) (A : ℂ) (q v : Plane → ℂ) :=
  A * P1S4Integral.term
    (input (mask (screen hr K.first.stop) h) (side K.first.W h (-t 0) x))
    (input (mask (screen hr K.third.stop) h) (side K.third.W h (-t 2) x))
    (middle (mask (screen hr K.second.start) h) (mask (screen hr K.second.stop) h)
      (hub K.second.W h (t 1))) q v

end Triplet
end Helmholtz.Nontrapping.ShellGain.Early
end
