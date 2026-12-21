import WaLow

/-! Lemma 2.2. Negating the all-frequency estimate produces physical
operators and admissible parameters. It cannot be invoked on an empty
class. Local high-frequency coercivity forces the parameters into a compact
positive interval. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate RealInnerProductSpace
namespace Helmholtz.WaveWindow.Control

open Helmholtz.Direct.Cut (Resolvent Synthesis ResolventBound SynthesisBound)
open Helmholtz.Paper.SmoothRows (rawForced cutResolvent agreesOn)
open Helmholtz.Concentration Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding.Coarse Helmholtz.Concentration.Virial
open Helmholtz.Concentration.LocalResolvent (radiates)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball onBall ball_ae)
open Helmholtz.Direct.Comparison (Field diskNorm disk_extension WeakPartial)

variable {A Z : Set Coef} {R : Coef → ℝ → Resolvent} {S a k₀ : ℝ}

theorem failures (hk₀ : 0 < k₀)
    (h : ¬ ∃ C : ℝ, 0 ≤ C ∧ ResolventBound A R k₀ C) :
    ∃ n : ℕ → Coef, ∃ k : ℕ → ℝ, (∀ i, n i ∈ A) ∧
      (∀ i, k₀ ≤ k i) ∧ ∀ i : ℕ, (i:ℝ) < k i*‖R (n i) (k i)‖ := by
  have hx : ∀ i : ℕ, ∃ n ∈ A, ∃ k : ℝ, k₀ ≤ k ∧ (i:ℝ) < k*‖R n k‖ := by
    intro i
    by_contra! hi
    apply h
    refine ⟨i,by positivity,?_⟩
    intro n hn k hk
    rw [le_div_iff₀ (hk₀.trans_le hk),mul_comm]
    exact hi n hn k hk
  choose n hn k hk hbad using hx
  exact ⟨n,k,hn,hk,hbad⟩

theorem subsequence_large {φ : ℕ → ℕ} (hφ : StrictMono φ) (C : ℝ) :
    ∀ᶠ i in atTop, C < (φ i:ℝ) := by
  obtain ⟨N,hN⟩ := exists_nat_gt C
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop N)] with i hi
  exact hN.trans_le (by exact_mod_cast hi)

theorem failure_window (hG : ClassicalGreen) (ha : 0 < a)
    {m : Coef} (hm : Eligible a m) (hp : LocalThree m)
    {n : ℕ → Coef} {k : ℕ → ℝ} {T : ℕ → Resolvent} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hn : ∀ i, Eligible a (n i)) (hk : ∀ i, k₀ ≤ k i)
    (hr : ∀ i, Canonical (T i) (n i) (k i) S) (ht : TendsOnThree n m)
    (hbad : ∀ i, (φ i:ℝ) < k i*‖T i‖) :
    ∃ K : ℝ, ∀ᶠ i in atTop, k i ∈ Icc k₀ K := by
  obtain ⟨ε,K,C,hε,_,_,h⟩ := local_operator hG ha hm.1 hp S
  refine ⟨K,?_⟩
  filter_upwards [ht ε hε,subsequence_large hφ C] with i he hc
  refine ⟨hk i,?_⟩
  by_contra! hl
  exact (not_lt_of_ge (h _ (hn i) he _ hl.le _ (hr i))) (hc.trans (hbad i))

#print axioms failures
#print axioms subsequence_large
#print axioms failure_window
end Helmholtz.WaveWindow.Control
end
