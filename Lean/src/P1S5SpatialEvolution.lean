import CoAngularFlow
import Helmholtz.P1S5Separate

/-!
Class C. Lemma 5.9, source/main.tex 3021–3028, 3092–3104.
All Picard iterates of the actual angular field are differentiable
in the spatial parameter, as circle-valued functions.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration Real Filter Finset
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1650000

open Helmholtz.Concentration.MetricPair

abbrev JetField := Plane → ℝ → AngularJet
abbrev GenField := Plane → ℝ → GeneratorData

def SJet (z : Plane) (x : JetField) (D : ℕ) :=
  ∀ n r, n+r ≤ D → Spatial z (fun u t => x u t (n,r))

def SData (z : Plane) (a : GenField) (D : ℕ) :=
  ∀ k l, k+l ≤ D → Spatial z (fun u t => a u t k l)

def SepJet (z : Plane) (x : ℝ → JetField) (D : ℕ) :=
  ∀ n r, n+r ≤ D → Separate z (fun s u t => x s u t (n,r))

variable {D n r : ℕ} {z : Plane} {a : GenField}
    {x : ℝ → JetField} {y : JetField}

theorem separate_power (hx : SepJet z x D) (k : ℕ) (hn : n+r ≤ D) :
    Separate z (fun s u t => jetPower (x s u t) k n r) := by
  induction k generalizing n r with
  | zero => simp only [jetPower]; exact Separate.fixed z _
  | succ k ih =>
    simp only [jetPower]
    apply Separate.sum
    intro j hj
    apply Separate.sum
    intro l hl
    have hj' := mem_range.mp hj
    have hl' := mem_range.mp hl
    exact ((Separate.fixed z _).mul (hx j (l+1) (by omega))).mul
      (ih (n:=n-(j+1)) (r:=r-l) (by omega))

theorem separate_field (ha : SData z a D) (hx : SepJet z x D) (hn : n+r ≤ D) :
    Separate z (fun s u t => vectorField (a u t) (x s u t) (n,r)) := by
  simp only [vectorField]
  apply Separate.sum
  intro k hk
  apply Separate.sum
  intro l hl
  have hk' := mem_range.mp hk
  have hl' := mem_range.mp hl
  simp only [div_eq_mul_inv]
  exact (((Separate.fixed z _).mul (Separate.static (ha k l (by omega)))).mul
    (Separate.fixed z _)).mul (separate_power hx k (n:=n) (r:=r-l) (by omega))

theorem separate_stage (ha : SData z a D) (hy : SJet z y D) (l : ℕ) :
    SepJet z (fun s u t => stage (vectorField (a u t)) l s (y u t)) D := by
  induction l with
  | zero => exact fun n r hn => Separate.static (hy n r hn)
  | succ l ih =>
    intro n r hn
    simp only [stage]
    exact (Separate.static (hy n r hn)).add (separate_field ha ih hn).primitive

def moving (a : GenField) (y : JetField) (s : ℝ) : JetField :=
  fun u t => evolve order (vectorField (a u t)) s (y u t)

theorem separate_evolve (ha : SData z a D) (hy : SJet z y D) :
    SepJet z (moving a y) D :=
  fun n r hn => separate_stage ha hy (n+1) n r hn

theorem spatial_evolve (ha : SData z a D) (hy : SJet z y D) (s : ℝ) :
    SJet z (moving a y s) D :=
  fun n r hn => (separate_evolve ha hy n r hn).slice s

#print axioms separate_power
#print axioms separate_field
#print axioms separate_stage
#print axioms separate_evolve
#print axioms spatial_evolve
end Helmholtz.P1S5Flow
end
