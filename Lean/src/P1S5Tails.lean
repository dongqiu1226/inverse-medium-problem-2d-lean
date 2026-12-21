import P1S5MetricSymbols
import Helmholtz.P1Truncate

/-!
Class C. Lemma 5.9, source/main.tex 3102–3118, 3151–3157.
Uniform higher-order coefficients for the actual metric. Only the
vertical exterior needs the extra gain, so no estimate is imposed
on the complementary strip.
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

open Helmholtz.P1Stretch

theorem Built.metric_bounds (hu : Built G κ m B J F U) (hf : SymMap F)
    (hg : ConeDecay G c D) (hd : 7*J+10 ≤ D)
    (ha : Region A b J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc 0 1, ∀ z ∈ A, ‖z‖ < 1 → ∀ n ≤ J, 0 < n →
      |metric U h n z| ≤ C * h^(metricRate m n+b) := by
  have hs (n : ℕ) : ∃ C : ℝ, n ≤ J → 0 < n →
      ∀ h ∈ Ioc 0 1, ∀ z ∈ A, ‖z‖ < 1 → |metric U h n z| ≤ C * h^(metricRate m n+b) := by
    by_cases hn : n ≤ J ∧ 0 < n
    · obtain ⟨C,_,hC⟩ := (hu.energy_symbol hf hg (N:=0) (by omega) ha hn.1 hn.2).base.2
      exact ⟨C,fun _ _ h hh z hz hz' =>
        (Complex.abs_re_le_norm _).trans (hC h hh z hz hz' 0)⟩
    exact ⟨0,fun h h' => (hn ⟨h,h'⟩).elim⟩
  choose C hC using hs
  refine ⟨cap J (fun n _ => C n),cap_nonneg _ _,?_⟩
  intro h hh z ha hz n hn hp
  have hh' := hh.1
  exact (hC n hn hp h hh z ha hz).trans (mul_le_mul_of_nonneg_right
    (le_cap hn hn (fun n _ => C n)) (by positivity))

theorem Built.tails (hu : Built G κ m B J F U) (hf : SymMap F)
    (hg : ConeDecay G c D) (hd : 7*J+10 ≤ D) (hm : 5 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc 0 1, tailBound m C h (J-1) (metric U h) ∧
      ∀ z : Plane, ‖z‖ < 1/2 → 1/8 ≤ |z 1| → ∀ j < J-1,
        |metric U h (j+2) z| ≤ C * h^((J:ℝ)+2) := by
  obtain ⟨C,hC,hb⟩ := hu.metric_bounds hf hg hd (A:=univ) (b:=0) (.inl rfl)
  obtain ⟨M,hM,he⟩ := hu.metric_bounds hf hg hd (A:={z : Plane | 1/8 ≤ |z 1|})
    (b:=(J:ℝ)+2) (.inr ⟨rfl,fun _ hh => hh⟩)
  refine ⟨C+M,by positivity,?_⟩
  intro h hh
  have hp := hh.1
  constructor
  · intro z hz j hj
    have hv := hb h hh z (mem_univ _) (by linarith) (j+2) (by omega) (by omega)
    refine hv.trans ?_
    simp only [metricRate,add_zero,Nat.cast_add,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  intro z hz ha j hj
  refine (he h hh z ha (by linarith) (j+2) (by omega) (by omega)).trans ?_
  refine mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_ge hp hh.2 ?_)
    (by positivity) (by positivity)
  unfold metricRate
  have hj' : 0 ≤ ((j+2:ℕ):ℝ) := by positivity
  nlinarith

#print axioms Built.metric_bounds
#print axioms Built.tails
end Helmholtz.P1S5Flow
end
