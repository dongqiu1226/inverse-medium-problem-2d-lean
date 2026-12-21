import P1S5SymbolPhase
import P1S5FirstMetric
import Helmholtz.P1S5SymbolNorm

/-!
Class C. Lemma 5.9, source/main.tex 3086–3112, 3151–3157.
Propagate uniform bounds through the physical gradient product.
The exterior gain is preserved even when one factor is the zeroth
phase. The exceptional sharper estimate at degree one is separate.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration Real Filter Set
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1650000
open Helmholtz.Concentration.MetricPair
open Helmholtz.P1S5Cone

variable {G : Plane → ℂ} {κ h m B c b : ℝ} {J n q D N : ℕ} {F : Family}
    {U : ListField} {z : Plane} {A : Set Plane}

def metricRate (m : ℝ) (n : ℕ) := (n:ℝ)*(m-5/2)+1
def gradientRate (m b : ℝ) (n : ℕ) := if n = 0 then 0 else metricRate m n + b

def phaseGrad (U : ListField) (i : Fin 2) (n : ℕ) : ScaledField :=
  part i (fun h => phase U h n)

def energyFamily (U : ListField) (n : ℕ) : ScaledField :=
  fun h z => spatialEnergy (phase U h) n z

theorem direction_symbol (A : Set Plane) (N : ℕ) (i : Fin 2) :
    Symbol A N 0 (fun _ _ t => (direction t i:ℂ)) := by
  have hp : Function.Periodic (fun t => (direction t i:ℂ)) (2*π) := by
    intro t
    simp [direction,cos_add_two_pi,sin_add_two_pi]
  have hc : Continuous (fun t => (direction t i:ℂ)) := by
    fin_cases i <;> simp [direction] <;> fun_prop
  obtain ⟨w,hw⟩ := descend hp hc
  have hs : Control A 0 (fun _ _ t => (direction t i:ℂ)) := by
    refine ⟨fun _ _ z _ => ⟨fun _ => w,differentiableAt_const _,
      Eventually.of_forall (fun _ => hw)⟩,‖w‖,norm_nonneg _,?_⟩
    intro h hh y hy hz θ
    dsimp only
    rw [Real.rpow_zero,mul_one,← congrFun hw θ]
    exact w.norm_coe_le_norm _
  cases N with
  | zero => exact hs
  | succ N =>
    refine ⟨hs,fun j => (Symbol.zero A N _).congr ?_⟩
    intro h hh z hz
    funext t
    simp [part,Dx]

theorem Built.gradient_symbol (hu : Built G κ m B J F U) (hf : SymMap F)
    (hg : ConeDecay G c D) (hd : 2*(3*J+(N+1)+2)+J+4 ≤ D)
    (ha : Region A b J) (hn : n ≤ J) (i : Fin 2) :
    Symbol A N (gradientRate m b n) (phaseGrad U i n) := by
  cases n with
  | zero =>
    apply (direction_symbol A N i).congr
    intro h hh z hz
    funext t
    exact (base_dx (Φ:=phase U h) (t:=t) (fun y => rfl) z i).symm
  | succ n =>
    have hs := (hu.phase_symbol hf hg hd ha (n:=n) (by omega)).next i
    refine hs.relax ?_
    simp only [gradientRate,Nat.succ_ne_zero,if_false,metricRate,weight]
    push_cast
    linarith

theorem gradient_exponents {i : ℕ} (hi : i ≤ n) (hn : 0 < n) (hb : 0 ≤ b) (m : ℝ) :
    metricRate m n+b ≤ gradientRate m b i + gradientRate m b (n-i) := by
  unfold gradientRate
  split_ifs with h₁ h₂ h₃
  · omega
  · subst i
    simp [metricRate]
  · have he : i=n := by omega
    simp [metricRate,he]
  unfold metricRate
  rw [Nat.cast_sub hi]
  nlinarith

theorem Built.energy_symbol (hu : Built G κ m B J F U) (hf : SymMap F)
    (hg : ConeDecay G c D) (hd : 2*(3*J+(N+1)+2)+J+4 ≤ D)
    (ha : Region A b J) (hn : n ≤ J) (hp : 0 < n) :
    Symbol A N (metricRate m n+b) (energyFamily U n) := by
  change Symbol A N (metricRate m n+b)
    (fun h z t => ∑ j ∈ Finset.range (n+1), ∑ i : Fin 2,
      phaseGrad U i j h z t * phaseGrad U i (n-j) h z t)
  apply Symbol.sum
  intro j hj
  have hj' : j ≤ n := by have := Finset.mem_range.mp hj;omega
  apply Symbol.sum
  intro i _
  exact ((hu.gradient_symbol hf hg hd ha (hj'.trans hn) i).mul
    (hu.gradient_symbol hf hg hd ha ((Nat.sub_le n j).trans hn) i)).relax
      (gradient_exponents hj' hp ha.nonneg _)

#print axioms direction_symbol
#print axioms Built.gradient_symbol
#print axioms gradient_exponents
#print axioms Built.energy_symbol
end Helmholtz.P1S5Flow
end
