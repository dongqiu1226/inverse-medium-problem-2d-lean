import WaNeighborhood
import CnCut

/-! Lemma 2.2, lines 429–451. A canonical cut acts on the entire ambient L²
space by first restricting the datum, then taking the outgoing solution
and restricting the output. A one-sided inverse property would not suffice
to control the norm on arbitrary data. -/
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

def TendsOnThree (n : ℕ → Coef) (m : Coef) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, NearBall m (n i) 3 ε

def LimitCompact (A Z : Set Coef) :=
  ∀ n : ℕ → Coef, (∀ i, n i ∈ A) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m ∈ Z, TendsOnThree (n ∘ φ) m

def Canonical (R : Resolvent) (m : Coef) (k S : ℝ) : Prop :=
  ∀ f : Ltwo, ∃ u F : Field, OutgoingDisk m u F k S ∧
    (∀ᵐ x : Node, F x = (ball S).indicator (fun y ↦ f y) x) ∧
    (∀ᵐ x : Node, R f x = (ball S).indicator u x)

theorem indicator_contraction (S : ℝ) (f : Field) (x : Node) :
    ‖(ball S).indicator f x‖ ≤ ‖f x‖ := by
  by_cases hx : x ∈ ball S
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx,norm_zero]
    exact norm_nonneg _

theorem local_operator (hG : ClassicalGreen)
    {m : Coef} {a : ℝ} (ha : 0 < a) (hm : ContDiff ℝ 1 m)
    (hp : LocalThree m) (S : ℝ) :
    ∃ ε K C : ℝ, 0 < ε ∧ 0 < K ∧ 0 ≤ C ∧
      ∀ n : Coef, Eligible a n → NearBall m n 3 ε →
      ∀ k : ℝ, K ≤ k → ∀ R : Resolvent, Canonical R n k S → k*‖R‖ ≤ C := by
  obtain ⟨ε,K,C,r,hε,hK,hC,hr,h⟩ := local_high_frequency hG ha hm hp S
  refine ⟨ε,K,C,hε,hK,hC,?_⟩
  intro n hn he k hk R hR
  have hk' := hK.trans_le hk
  rw [mul_comm,← le_div_iff₀ hk']
  apply R.opNorm_le_bound (by positivity)
  intro f
  obtain ⟨u,F,hu,hf,hw⟩ := hR f
  have h₁ := bounded_source (f:=f) hu.squareF (hf.mono fun x hx ↦ by
    rw [hx]
    exact indicator_contraction _ _ _) r
  have h₂ := bounded_observation (w:=R f) hu.continuousU hr
    (hw.mono fun x hx ↦ le_of_eq (congrArg norm hx))
  have h₃ := (mul_le_mul_of_nonneg_left h₂ hk'.le).trans
    ((h n hn he k hk u F hu).trans (mul_le_mul_of_nonneg_left h₁ hC))
  rw [div_mul_eq_mul_div,le_div_iff₀ hk',mul_comm]
  exact h₃

#print axioms indicator_contraction
#print axioms local_operator
end Helmholtz.WaveWindow.Control
end
