import P1S5SpatialPower
import P1S5Compatible
import Helmholtz.P1S5SpatialGraph
import CoGeneratorWeights

/-!
Class C. Lemma 5.9, source/main.tex 3021–3028, 3102–3112.
The full spatial gradient series includes the initial plane wave.
Its angular derivative is the gradient of the angular derivative,
also at zeroth order.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration Real Filter Finset
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1650000
open Helmholtz.Concentration.MetricPair

def JReg (z : Plane) (x : JetField) (D : ℕ) :=
  SJet z x D ∧ ∀ᶠ u in 𝓝 z, JetChain (x u) D

def GReg (z : Plane) (a : GenField) (D : ℕ) :=
  SData z a D ∧ ∀ᶠ u in 𝓝 z, DataChain (a u) D

def gradients (x : JetField) (z : Plane) (t : ℝ) (i : Fin 2) :=
  consC (direction t i : ℂ) (gradC x z (basisVec i) t 0)

def turns (x : JetField) (z : Plane) (t : ℝ) (i : Fin 2) :=
  consC (intercept (basisVec i) t:ℂ) (gradC x z (basisVec i) t 1)

def traceC (x : JetField) (z : Plane) (t : ℝ) : SeqC :=
  fun n => ∑ i : Fin 2, prodC (gradients x z t i) (gradients x z t i) n

def turnC (x : JetField) (z : Plane) (t : ℝ) : SeqC :=
  fun n => ∑ i : Fin 2, (prodC (turns x z t i) (gradients x z t i) n +
    prodC (gradients x z t i) (turns x z t i) n)

variable {z : Plane} {x : JetField} {a : GenField} {D n : ℕ}

theorem moving_zero (a : GenField) (x : JetField) : moving a x 0 = x :=
  funext fun u => funext fun t => evolve_zero (vector_weight (a u t)) _

theorem JReg.moving (hx : JReg z x D) (ha : GReg z a D) (s : ℝ) :
    JReg z (P1S5Flow.moving a x s) D := by
  refine ⟨spatial_evolve ha.1 hx.1 s,?_⟩
  filter_upwards [ha.2,hx.2] with u h₁ h₂
  exact evolve_chain h₁ h₂ s

theorem direction_deriv (t : ℝ) (i : Fin 2) :
    HasDerivAt (fun θ => (direction θ i : ℂ)) (intercept (basisVec i) t:ℂ) t := by
  fin_cases i
  · simpa [direction,intercept,basisVec] using (Real.hasDerivAt_cos t).ofReal_comp
  simpa [direction,intercept,basisVec] using (Real.hasDerivAt_sin t).ofReal_comp

theorem JReg.grad_turn (hx : JReg z x D) (hn : n ≤ D) (t : ℝ) (i : Fin 2) :
    HasDerivAt (fun θ => gradients x z θ i n) (turns x z t i n) t := by
  cases n with
  | zero => exact direction_deriv _ _
  | succ n =>
    have h : ∀ᶠ u in 𝓝 z, ∀ s,
        HasDerivAt (fun θ => x u θ (n,0)) (x u s (n,1)) s := by
      filter_upwards [hx.2] with u hu
      exact hu n 0 (by omega)
    exact (hx.1 n 0 (by omega)).angle (hx.1 n 1 hn) h (basisVec i) t

theorem JReg.trace_turn (hx : JReg z x D) (hn : n ≤ D) (t : ℝ) :
    HasDerivAt (fun θ => traceC x z θ n) (turnC x z t n) t := by
  unfold traceC turnC
  apply HasDerivAt.fun_sum
  intro i hi
  exact prod_derivative (x:=fun θ => gradients x z θ i) (y:=fun θ => gradients x z θ i)
    (fun j hj => hx.grad_turn (hj.trans hn) t i)
    (fun j hj => hx.grad_turn (hj.trans hn) t i)

#print axioms moving_zero
#print axioms JReg.moving
#print axioms direction_deriv
#print axioms JReg.grad_turn
#print axioms JReg.trace_turn
end Helmholtz.P1S5Flow
end
