import WaTotal

/-! Lemma 2.2, both estimates under the free jump. No assumption about the
jump of the total field, uniform high-frequency resolvent bounds, or
uniform control of the Herglotz superposition is made. -/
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
open Helmholtz.Paper.SmoothRows Helmholtz.Direct.Cut
open Helmholtz.Direct.Comparison (Herglotz)

def PhysicalTotal (V : Synthesis) (n : Coef) (k S : ℝ) :=
  ∃ U : Node → ℝ → ℂ, totalSolution n k U ∧ CutTotal V U S

theorem direct_of_free_jump {A Z : Set Coef} {R : Coef → ℝ → Resolvent}
    {V : Coef → ℝ → Synthesis} {W : ℝ → Synthesis}
    {P : Coef → Resolvent} {G : ℝ → Resolvent} {S a k₀ : ℝ}
    (hG : ClassicalGreen) (hd : HomogeneousUnique) (hp : Herglotz)
    (hg : FreeCut S G) (hw : ∀ k : ℝ, 0 < k → FreeSynthesis (W k) k S)
    (hj : ∀ k : ℝ, 0 < k → Jump (G k) (W k))
    (ha : 0 < a) (hk₀ : 0 < k₀) (hS : 3/2 < S) (hA : ∀ n ∈ A, Eligible a n)
    (hZ : ∀ m ∈ Z, Eligible a m ∧ LocalThree m) (hc : LimitCompact A Z)
    (hP : HasContrast (A ∪ Z) P) (hpoint : PointwiseSolvable S Z)
    (hR : ∀ n ∈ A, ∀ k : ℝ, k₀ ≤ k → Canonical (R n k) n k S)
    (hV : ∀ n ∈ A, ∀ k : ℝ, k₀ ≤ k → PhysicalTotal (V n k) n k S) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ResolventBound A R k₀ C ∧ SynthesisBound A V k₀ D ∧
      ∀ n ∈ A, ∀ k : ℝ, k₀ ≤ k →
        Jump (R n k) (V n k) ∧
        ∀ r L : ℝ, r < S → L < S → cutResolvent (R n k) n k r L := by
  have hu := disk_unique hd
  obtain ⟨C,hC,hb⟩ := uniform_resolvent hG hu hg ha hk₀ hA hZ hc hP hpoint hR
  have hJ : ∀ n ∈ A, ∀ k : ℝ, k₀ ≤ k → Jump (R n k) (V n k) := by
    intro n hn k hk
    have ht := hk₀.trans_le hk
    obtain ⟨U,hU,hcut⟩ := hV n hn k hk
    have h₁ := hP n (mem_union_left _ hn)
    have h₂ := hR n hn k hk
    have h₃ := scattered_formula hu hp ht hS ha (hA n hn) hU (hw k ht) hcut h₁ h₂
    exact physical_jump hu h₂ (hg k ht).1 h₁ ha (hA n hn) (hj k ht) h₃
  refine ⟨C,_,hC,Real.sqrt_nonneg _,hb,transfer hk₀ hJ hb,?_⟩
  intro n hn k hk
  refine ⟨hJ n hn k hk,?_⟩
  intro r L hr hL
  exact cut_from_canonical hu (hR n hn k hk) ha (hA n hn) (hk₀.trans_le hk) hS hr hL

#print axioms direct_of_free_jump
end Helmholtz.WaveWindow.Control
end
