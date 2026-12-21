import Helmholtz.P1S5SymbolTime
import P1S5SpatialEvolution
import P1S5Power

/-!
Class C. Lemma 5.9, source/main.tex 3092–3104.
All spatial derivatives of the scaled Picard flow. The positive
extra factor is carried by the generator, so it persists in the
increment even when the input has only the ordinary bound.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration Real Filter Finset
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1650000
open Helmholtz.Concentration.MetricPair

abbrev ScaleJet := ℝ → JetField
abbrev ScaleGen := ℝ → GenField

def Symbols (A : Set Plane) (N : ℕ) (α b : ℝ) (D : ℕ) (x : ScaleJet) :=
  ∀ n r, n+r ≤ D → Symbol A N (weight α n r+b) (fun h u t => x h u t (n,r))

def GenSymbols (A : Set Plane) (N : ℕ) (α b : ℝ) (D : ℕ) (a : ScaleGen) :=
  ∀ k l, k+l ≤ D → Symbol A N (gweight α k l+b) (fun h u t => a h u t k l)

def TimedSymbols (A : Set Plane) (N : ℕ) (α : ℝ) (D : ℕ) (x : ℝ → ScaleJet) :=
  ∀ n r, n+r ≤ D → Timed A N (weight α n r) (fun s h u t => x s h u t (n,r))

variable {A : Set Plane} {N D n r : ℕ} {α b : ℝ} {x : ℝ → ScaleJet}
    {a : ScaleGen} {y : ScaleJet}

theorem symbol_power (hx : TimedSymbols A N α D x) (k : ℕ) (hn : n+r ≤ D) :
    Timed A N (pweight α k n r)
      (fun s h u t => jetPower (x s h u t) k n r) := by
  induction k generalizing n r with
  | zero =>
    simp only [jetPower]
    by_cases he : n=0 ∧ r=0
    · rcases he with ⟨rfl,rfl⟩
      simpa [pweight] using Timed.static (Symbol.fixed A N 1)
    simp only [he,if_false]
    exact Timed.zero _ _ _
  | succ k ih =>
    simp only [jetPower]
    apply Timed.sum
    intro j hj
    apply Timed.sum
    intro l hl
    have hj' := mem_range.mp hj
    have hl' : l ≤ r := by have := mem_range.mp hl;omega
    rw [← weight_shift hj' hl']
    exact ((hx j (l+1) (by omega)).scale _).mul (ih (by omega))

theorem symbol_field (ha : GenSymbols A N α b D a) (hx : TimedSymbols A N α D x)
    (hn : n+r ≤ D) :
    Timed A N (weight α n r+(1/2+b))
      (fun s h u t => vectorField (a h u t) (x s h u t) (n,r)) := by
  simp only [vectorField]
  apply Timed.sum
  intro k hk
  apply Timed.sum
  intro l hl
  have hk' := mem_range.mp hk
  have hl' : l ≤ r := by have := mem_range.mp hl;omega
  rw [show weight α n r+(1/2+b) = gweight α k l+b+pweight α k n (r-l) by
    rw [← add_assoc,← generator_shift hl'];ring]
  simp only [div_eq_inv_mul]
  exact (((Timed.static (ha k l (by omega))).scale _).scale _).mul
    (symbol_power hx k (by omega))

theorem symbol_stage (ha : GenSymbols A N α b D a) (hb : 0 ≤ b)
    (hy : Symbols A N α 0 D y) (l : ℕ) :
    TimedSymbols A N α D
      (fun s h u t => stage (vectorField (a h u t)) l s (y h u t)) := by
  have ht (i j : ℕ) (hi : i+j ≤ D) :=
    Timed.static ((hy i j hi).relax (q:=weight α i j) (by simp))
  induction l with
  | zero => exact ht
  | succ l ih =>
    intro n r hn
    simp only [stage]
    exact (ht n r hn).add ((symbol_field ha ih hn).accumulate.relax (by linarith))

theorem symbol_evolve (ha : GenSymbols A N α b D a) (hb : 0 ≤ b)
    (hy : Symbols A N α 0 D y) :
    TimedSymbols A N α D (fun s h => moving (a h) (y h) s) :=
  fun n r hn => symbol_stage ha hb hy (n+1) n r hn

theorem symbol_change (ha : GenSymbols A N α b D a) (hb : 0 ≤ b)
    (hy : Symbols A N α 0 D y) (s : ℝ) :
    Symbols A N α (1/2+b) D
      (fun h u t i => moving (a h) (y h) s u t i - y h u t i) := by
  intro n r hn
  have ht := (symbol_field ha (symbol_evolve ha hb hy) hn).accumulate.slice s
  apply ht.congr
  intro h hh u hu
  funext t
  change _ = evolve order (vectorField (a h u t)) s (y h u t) (n,r) - _
  rw [evolve_eq (vector_weight (a h u t)),add_sub_cancel_left]
  rfl

#print axioms symbol_power
#print axioms symbol_field
#print axioms symbol_stage
#print axioms symbol_evolve
#print axioms symbol_change
end Helmholtz.P1S5Flow
end
