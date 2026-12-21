import P1S5Velocity
import P1S5GradPair

/-!
Class C. Lemma 5.9, source/main.tex 3021–3028, 3102–3112.
The spatial energy of the actual Picard flow satisfies
∂ₛE = λ aₚ ∂θE, coefficient by coefficient. The argument is
pointwise in θ, and uses no Fourier convolution hypotheses.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration Real Filter Finset
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1650000
open Helmholtz.Concentration.MetricPair

def drift (D : ℕ) (a : GenField) (x : JetField) (z : Plane) (t : ℝ) :=
  consC 0 (velocity D (a z t) (x z t))

variable {D n m : ℕ} {a : GenField} {x : JetField} {z : Plane}

theorem dx_moving (ha : SData z a D) (hx : SJet z x D) (hn : n ≤ D)
    (v : Plane) (s t : ℝ) :
    HasDerivAt (fun u => gradC (moving a x u) z v t 0 n)
      (Dx z v (fun y θ => vectorField (a y θ) (moving a x s y θ) (n,0)) t) s := by
  let f : TimeField := fun r y θ => vectorField (a y θ) (moving a x r y θ) (n,0)
  have hf : Separate z f := separate_field ha (separate_evolve ha hx) (r:=0) hn
  have he (u : ℝ) : (fun y θ => moving a x u y θ (n,0)) =
      fun y θ => x y θ (n,0) + primitive f u y θ := by
    funext y θ
    exact evolve_eq (vector_weight (a y θ)) u (x y θ) (n,0)
  simp only [gradC,he,fun r => Dx_add (hx n 0 hn) (hf.primitive.slice r)]
  exact (hf.derivative v s t).const_add _

theorem gradients_moving (ha : SData z a D) (hi : InterceptLaw z a D)
    (hx : SJet z x D) (hn : n ≤ D) (s t : ℝ) (i : Fin 2) :
    HasDerivAt (fun u => gradients (moving a x u) z t i n)
      (prodC (drift D a (moving a x s) z t) (turns (moving a x s) z t i) n) s := by
  cases n with
  | zero =>
    simp only [drift,prod_null,range_zero,sum_empty]
    exact hasDerivAt_const _ _
  | succ n =>
    have h := dx_moving ha hx (n:=n) (by omega) (basisVec i) s t
    rw [velocity_formula ha hi (spatial_evolve ha hx s) (by omega)] at h
    rw [drift,prod_shift,consC,prod_comm]
    exact h

theorem trace_moving (ha : SData z a D) (hi : InterceptLaw z a D)
    (hx : SJet z x D) (hn : n ≤ D) (s t : ℝ) :
    HasDerivAt (fun u => traceC (moving a x u) z t n)
      (prodC (drift D a (moving a x s) z t) (turnC (moving a x s) z t) n) s := by
  unfold traceC turnC
  rw [prod_sum univ _ (fun i j => prodC (turns (moving a x s) z t i)
    (gradients (moving a x s) z t i) j + prodC (gradients (moving a x s) z t i)
      (turns (moving a x s) z t i) j)]
  apply HasDerivAt.fun_sum
  intro i _
  have hd := prod_derivative (n:=n) (x:=fun u => gradients (moving a x u) z t i)
    (y:=fun u => gradients (moving a x u) z t i)
    (u:=prodC (drift D a (moving a x s) z t) (turns (moving a x s) z t i))
    (v:=prodC (drift D a (moving a x s) z t) (turns (moving a x s) z t i))
    (fun j hj => gradients_moving ha hi hx (hj.trans hn) s t i)
    (fun j hj => gradients_moving ha hi hx (hj.trans hn) s t i)
  rw [prod_assoc,prod_swap (gradients _ _ _ _) (drift _ _ _ _ _)] at hd
  rw [prod_add]
  exact hd

def FlatC (x : JetField) (z : Plane) (m : ℕ) :=
  ∀ i < m, ∀ t, traceC x z t i = traceC x z 0 i

theorem trace_invariant (ha : GReg z a D) (hi : InterceptLaw z a D)
    (hx : JReg z x D) (hm : m ≤ D) (hf : FlatC x z m) (hn : n ≤ m)
    (s t : ℝ) : traceC (moving a x s) z t n = traceC x z t n := by
  induction n using Nat.strong_induction_on generalizing s t with
  | h n ih =>
    have hd (r : ℝ) : HasDerivAt (fun u => traceC (moving a x u) z t n) 0 r := by
      have h := trace_moving ha.1 hi hx.1 (hn.trans hm) r t
      apply h.congr_deriv
      rw [drift,prod_null]
      apply sum_eq_zero
      intro i hI
      have hj : n-(i+1) < n := by have := mem_range.mp hI;omega
      have he : (fun θ => traceC (moving a x r) z θ (n-(i+1))) =
          fun _ => traceC x z 0 (n-(i+1)) := by
        funext θ
        exact (ih _ hj (hj.le.trans hn) r θ).trans (hf _ (hj.trans_le hn) θ)
      have ht := (hx.moving ha r).trace_turn (hj.le.trans (hn.trans hm)) t
      rw [he] at ht
      rw [ht.unique (hasDerivAt_const _ _),mul_zero]
    simpa only [moving_zero] using is_const_of_deriv_eq_zero
      (f:=fun u => traceC (moving a x u) z t n) (fun r => (hd r).differentiableAt)
      (fun r => (hd r).deriv) s 0

#print axioms dx_moving
#print axioms gradients_moving
#print axioms trace_moving
#print axioms trace_invariant
end Helmholtz.P1S5Flow
end
