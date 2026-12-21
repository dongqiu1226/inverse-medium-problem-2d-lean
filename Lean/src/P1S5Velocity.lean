import P1S5SpatialPower
import CoGeneratorWeights

/-!
Class C. Lemma 5.9, source/main.tex 3021–3028, 3102–3112.
The velocity in the transport equation is the Taylor polynomial
of the first intercept derivative. All sums are finite. The last
coefficient vanishes where the upper limit is shifted.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration Real Filter Finset
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1650000
open Helmholtz.Concentration.MetricPair

def scalarC (a : GenField) (k : ℕ) : Field := fun u t => a u t k 0

def InterceptLaw (z : Plane) (a : GenField) (D : ℕ) :=
  ∀ k < D, ∀ v t, Dx z v (scalarC a k) t = (intercept v t:ℂ) * a z t (k+1) 0

def velocity (D : ℕ) (a : GeneratorData) (x : AngularJet) : SeqC :=
  fun n => ∑ k ∈ range D, ((k.factorial:ℂ)⁻¹ * a (k+1) 0) * powerC x k n

variable {z v : Plane} {x : JetField} {D n : ℕ} {a : GenField}

theorem vector_extend (hn : n ≤ D) (a : GeneratorData) (x : AngularJet) :
    vectorField a x (n,0) =
      ∑ k ∈ range (D+1), (k.factorial:ℂ)⁻¹ * (a k 0 * powerC x k n) := by
  rw [← sum_subset (f:=fun k : ℕ => (k.factorial:ℂ)⁻¹ * (a k 0 * powerC x k n)) (s₁:=range (n+1)) (s₂:=range (D+1))
    (range_mono (by omega)) (by
      intro k hk he
      have h : n < k := by simp only [mem_range,not_lt] at he;omega
      simp [powerC,power_vanish x h])]
  simp only [vectorField,Nat.zero_add,sum_range_one,Nat.choose_zero_right,Nat.cast_one,one_mul,
    Nat.sub_zero,div_eq_inv_mul,powerC,mul_assoc]

theorem vector_derivative (ha : SData z a D) (hx : SJet z x D) (hn : n ≤ D)
    (v : Plane) (t : ℝ) :
    Dx z v (fun u θ => vectorField (a u θ) (x u θ) (n,0)) t =
      (∑ k ∈ range (D+1), (k.factorial:ℂ)⁻¹ * (Dx z v (scalarC a k) t *
        powerC (x z t) k n)) +
      ∑ k ∈ range (D+1), (k.factorial:ℂ)⁻¹ * (a z t k 0 * dpowerC x z v t k n) := by
  have hb (k : ℕ) (hk : k ∈ range (D+1)) : Spatial z (scalarC a k) :=
    ha k 0 (by have := mem_range.mp hk;omega)
  have hf (k : ℕ) (hk : k ∈ range (D+1)) :=
    ((hb k hk).mul (hx.power k hn)).scale ((k.factorial:ℂ)⁻¹)
  simp only [vector_extend hn]
  change Dx z v (fun u θ => ∑ k ∈ range (D+1), (k.factorial:ℂ)⁻¹ *
    (scalarC a k u θ * powerC (x u θ) k n)) t = _
  rw [Dx_sum hf,← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  rw [Dx_scale ((hb k hk).mul (hx.power k hn)),Dx_mul (hb k hk) (hx.power k hn),mul_add]
  rfl

theorem velocity_constant (hi : InterceptLaw z a D) (hn : n < D)
    (x : AngularJet) (v : Plane) (t : ℝ) :
    (∑ k ∈ range (D+1), (k.factorial:ℂ)⁻¹ * (Dx z v (scalarC a k) t *
        powerC x k n)) = (intercept v t:ℂ) * velocity D (a z t) x n := by
  rw [sum_range_succ,show powerC x D n = 0 from power_vanish x hn _,mul_zero,mul_zero,
    add_zero,velocity,mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [hi k (mem_range.mp hk)]
  ring

theorem velocity_remainder (hx : SJet z x D) (hn : n ≤ D)
    (a : GeneratorData) (v : Plane) (t : ℝ) :
    (∑ k ∈ range (D+1), (k.factorial:ℂ)⁻¹ * (a k 0 * dpowerC x z v t k n)) =
       prodC (angularGrad x z v t) (velocity D a (x z t)) n := by
  unfold velocity
  rw [sum_range_succ',dpower_zero,mul_zero,mul_zero,add_zero,
    prod_sum (range D) (angularGrad x z v t)
      (fun k i => (k.factorial:ℂ)⁻¹ * a (k+1) 0 * powerC (x z t) k i)]
  apply sum_congr rfl
  intro k hk
  rw [power_gradient hx hn,prod_scale,Nat.factorial_succ,Nat.cast_mul]
  have hn' : ((k+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [mul_inv_rev]
  field_simp

theorem velocity_formula (ha : SData z a D) (hi : InterceptLaw z a D)
    (hx : SJet z x D) (hn : n < D) (v : Plane) (t : ℝ) :
    Dx z v (fun u θ => vectorField (a u θ) (x u θ) (n,0)) t =
      prodC (consC (intercept v t:ℂ) (gradC x z v t 1))
        (velocity D (a z t) (x z t)) n := by
  rw [vector_derivative ha hx hn.le,velocity_constant hi hn,velocity_remainder hx hn.le]
  cases n with
  | zero => simp [prodC,angularGrad,consC]
  | succ n => rw [angularGrad,prod_cons,prod_cons,zero_mul,zero_add]

#print axioms vector_extend
#print axioms vector_derivative
#print axioms velocity_constant
#print axioms velocity_remainder
#print axioms velocity_formula
end Helmholtz.P1S5Flow
end
