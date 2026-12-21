import P1S5SpatialEvolution
import Helmholtz.P1S5SpatialFlow
import Helmholtz.P1S5Convolution

/-!
Class C. Lemma 5.9, source/main.tex 3021–3028, 3102–3112.
Differentiate the true formal powers of the angular derivative.
The leading zero makes the differentiated recursion triangular.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration Real Filter Finset
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1650000
open Helmholtz.Concentration.MetricPair

def powerC (x : AngularJet) (k : ℕ) : SeqC := fun n => jetPower x k n 0
def angleC (x : AngularJet) := consC 0 (fun i => x (i,1))
def gradC (x : JetField) (z v : Plane) (t : ℝ) (r : ℕ) : SeqC :=
  fun i => Dx z v (fun u θ => x u θ (i,r)) t
def angularGrad (x : JetField) (z v : Plane) (t : ℝ) :=
  consC 0 (gradC x z v t 1)
def dpowerC (x : JetField) (z v : Plane) (t : ℝ) (k : ℕ) : SeqC :=
  fun n => Dx z v (fun u θ => powerC (x u θ) k n) t

variable {z v : Plane} {x : JetField} {D n : ℕ}

theorem powerC_succ (u : AngularJet) (k : ℕ) :
    powerC u (k+1) = prodC (angleC u) (powerC u k) := by
  funext n
  rw [angleC,prod_null]
  simp [powerC,jetPower]

theorem dpower_zero (x : JetField) (z v : Plane) (t : ℝ) :
    dpowerC x z v t 0 = fun _ => 0 := by
  funext n
  simp [dpowerC,powerC,jetPower,Dx]

theorem SJet.power (hx : SJet z x D) (k : ℕ) (hn : n ≤ D) :
    Spatial z (fun u θ => powerC (x u θ) k n) := by
  have ht : SepJet z (fun _ => x) D := fun j r hj => Separate.static (hx j r hj)
  exact (separate_power ht k (n:=n) (r:=0) hn).slice 0

theorem power_step_deriv (hx : SJet z x D) (hn : n ≤ D)
    (v : Plane) (t : ℝ) (k : ℕ) :
    dpowerC x z v t (k+1) n =
      prodC (angularGrad x z v t) (powerC (x z t) k) n +
      prodC (angleC (x z t)) (dpowerC x z v t k) n := by
  have h₁ (i : ℕ) (hi : i ∈ range n) := hx i 1
    (by have := mem_range.mp hi; omega)
  have h₂ (i : ℕ) := hx.power k ((Nat.sub_le n (i+1)).trans hn)
  change Dx z v (fun u θ => powerC (x u θ) (k+1) n) t = _
  simp only [powerC_succ,angularGrad,angleC,prod_null]
  rw [Dx_sum (fun i hi => (h₁ i hi).mul (h₂ i)),← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  exact Dx_mul (h₁ i hi) (h₂ i) v t

theorem power_gradient (hx : SJet z x D) (hn : n ≤ D)
    (v : Plane) (t : ℝ) (k : ℕ) :
    dpowerC x z v t (k+1) n =
      ((k+1:ℕ):ℂ) * prodC (angularGrad x z v t) (powerC (x z t) k) n := by
  induction k generalizing n with
  | zero =>
    rw [power_step_deriv hx hn,dpower_zero]
    simp [prodC]
  | succ k ih =>
    rw [power_step_deriv hx hn]
    have he := prod_congr (x:=angleC (x z t)) (y:=dpowerC x z v t (k+1))
      (z:=angleC (x z t))
      (w:=fun i => ((k+1:ℕ):ℂ)*prodC (angularGrad x z v t) (powerC (x z t) k) i)
      (n:=n) (fun _ _ => rfl) (fun i hi => ih (hi.trans hn))
    rw [he,prod_scale,prod_swap,← powerC_succ]
    push_cast
    ring

#print axioms powerC_succ
#print axioms dpower_zero
#print axioms SJet.power
#print axioms power_step_deriv
#print axioms power_gradient
end Helmholtz.P1S5Flow
end
