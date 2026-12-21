import P1S5GradPair
import P1S5Restrict
import Helmholtz.P1S5EikonalOne
import Helmholtz.P1S5Nonnegative

/-!
Class C. Lemma 5.9, source/main.tex 3055–3067, 3102–3112.
Identify the formal energy with the expression in physical Fréchet
derivatives. A negative phase conjugate to a positive one has
the conjugate energy. The positive phase has no strictly negative
energy modes.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration Real Filter Finset
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1650000
open Helmholtz.Concentration.MetricPair

variable {J n : ℕ} {x : JetField} {z : Plane} {Φ Ψ : PhaseJet}

theorem gradients_match (hb : ∀ y t, Φ 0 y t = (inner ℝ y (direction t):ℂ))
    (hx : ∀ᶠ u in 𝓝 z, ∀ t, Match J (x u t) (jet Φ u t)) (hn : n ≤ J)
    (t : ℝ) (i : Fin 2) :
    gradients x z t i n = Dx z (basisVec i) (Φ n) t := by
  cases n with
  | zero => exact (base_dx (fun y => hb y t) z i).symm
  | succ n =>
    have he : (fun y => x y t (n,0)) =ᶠ[𝓝 z] fun y => Φ (n+1) y t := by
      filter_upwards [hx] with y hy
      simpa only [jet,iteratedDeriv_zero] using hy t n (by omega) 0 (by omega)
    exact congrArg (fun L : Plane →L[ℝ] ℂ => L (basisVec i)) he.fderiv_eq

theorem trace_match (hb : ∀ y t, Φ 0 y t = (inner ℝ y (direction t):ℂ))
    (hx : ∀ᶠ u in 𝓝 z, ∀ t, Match J (x u t) (jet Φ u t)) (hn : n ≤ J) (t : ℝ) :
    traceC x z t n = spatialEnergy Φ n z t := by
  simp only [traceC,prodC,spatialEnergy]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  apply sum_congr rfl
  intro i _
  rw [gradients_match hb hx (show j ≤ J by omega),gradients_match hb hx
    (show n-j ≤ J by omega)]
  rfl

theorem energy_star (hb : ∀ y t, Φ 0 y t = (inner ℝ y (direction t):ℂ))
    (hb' : ∀ y t, Ψ 0 y t = (inner ℝ y (direction t):ℂ))
    (hs : ∀ j < J, Spatial z (Φ (j+1)))
    (he : ∀ᶠ y in 𝓝 z, ∀ j < J, ∀ t, Ψ (j+1) y t = conj (Φ (j+1) y t))
    (hn : n ≤ J) (t : ℝ) :
    spatialEnergy Ψ n z t = conj (spatialEnergy Φ n z t) := by
  have hd (j : ℕ) (hj : j ≤ J) (v : Fin 2) :
      fderiv ℝ (fun y => Ψ j y t) z (basisVec v) =
      conj (fderiv ℝ (fun y => Φ j y t) z (basisVec v)) := by
    cases j with
    | zero =>
      rw [base_dx (fun y => hb' y t),base_dx (fun y => hb y t),Complex.conj_ofReal]
    | succ j =>
      have hf : (fun y => Ψ (j+1) y t) =ᶠ[𝓝 z] fun y => star (Φ (j+1) y t) := by
        filter_upwards [he] with y hy
        exact hy j (by omega) t
      rw [hf.fderiv_eq,((hs j (by omega)).atPoint t).hasFDerivAt.star.fderiv]
      rfl
  simp only [spatialEnergy,map_sum,map_mul]
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  apply sum_congr rfl
  intro i _
  rw [hd j (by omega),hd _ (by omega : n-j ≤ J)]

theorem nonnegative_energy (hb : ∀ y t, Φ 0 y t = (inner ℝ y (direction t):ℂ))
    (hs : ∀ j < J, ∀ v, Signed true (Dx z v (Φ (j+1)))) (hn : n ≤ J) (hp : 0 < n) :
    Nonnegative (fun t => spatialEnergy Φ n z t) := by
  unfold spatialEnergy
  apply Nonnegative.sum
  intro j hj
  have h := mem_range.mp hj
  apply Nonnegative.sum
  intro i _
  cases j with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [Nat.sub_zero,fun t => base_dx (fun y => hb y t) z i]
      exact (hs n (by omega) (basisVec i)).direction_mul i
  | succ j =>
    have hv := hs j (by omega) (basisVec i)
    generalize he : n-(j+1) = r
    cases r with
    | zero =>
      simp only [fun t => base_dx (fun y => hb y t) z i]
      simpa only [mul_comm,Dx] using hv.direction_mul i
    | succ r =>
      exact (hv.mul (hs r (by omega) (basisVec i))).nonnegative

#print axioms gradients_match
#print axioms trace_match
#print axioms energy_star
#print axioms nonnegative_energy
end Helmholtz.P1S5Flow
end
