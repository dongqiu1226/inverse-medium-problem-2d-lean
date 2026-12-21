import FinishB3Actual
import FinishB1Finite
import FinishB3High
import NextD1Simple

/-! Lemma 5.2. The high and low frequency proofs use the same Green
field and the same real coefficient profiles. The upper interface
contains no choice of the beam or of a resolvent estimate. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Uniform
open MeasureTheory Set Filter Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.Interfaces (SimpleFamily)
open Helmholtz.HourD (ClassicalFacts CoreOptics)
open Helmholtz.Simple.Diff.Smoothing (SmoothBound)
open Helmholtz.Paper.Stationary (BoundedProbe)
open Helmholtz.Paper.WKB (TwoOrders)
open Helmholtz.Simple.PhaseLift.Single
open Helmholtz.Optimality.AngularParity.Disk.Wide (finite_field)
open Incoming (OpticalFormulas)
open Incoming.Boundary (Collar reference NormalVariationFormula)
open Defect (pole pole_norm)
open scoped Real Topology ContDiff
set_option maxHeartbeats 3900000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {S : Set Medium} {hs : SimpleFamily S} {γ A k K : ℝ}
    {H : Radial.Profile}

theorem bulk_band {L : ℝ} (hL : 0 ≤ L) (hk : 1 ≤ k) (hK : k ≤ K) :
    L ≤ (L * (K*Real.sqrt K))*k⁻¹*Real.sqrt (k⁻¹) := by
  have hp := zero_lt_one.trans_le hk
  have h₁ := mul_le_mul hK (Real.sqrt_le_sqrt hK) (Real.sqrt_nonneg _) (hp.le.trans hK)
  rw [Real.sqrt_inv,mul_assoc (L * _),← mul_inv,← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left h₁ hL)

theorem low_remainders (d : Collar hs γ) (h : RealCoefficients d)
    (c : ClassicalFacts H) (h₂ : TwoOrders H) (hg : Helmholtz.HourD.Geometry S)
    (q : Observation) (K : ℝ) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ n ∈ S, ∀ k : ℝ, 1 ≤ k → k ≤ K →
      Remainders d (canonicalObservationE c h₂ q) C B n k := by
  let s := reference d
  let g := layout d
  let o := canonicalObservationE c h₂ q
  obtain ⟨B,hB,hu⟩ := finite_field c h₂ hg s q K g.small
  obtain ⟨A,_,hv⟩ := fixed_profiles d h
  let V := bulkMass s (B+A)
  let E := traceMass s (4*g.r) (B+A)
  let C := max 1 (max (V * (K*Real.sqrt K)) (E*K))
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C,B,hC,hB,?_⟩
  intro n hn k hk hk'
  have h₀ := zero_lt_one.trans_le hk
  have hpt (x : Plane) (t : ℝ) (hx : ObservationPair d x t) :
      ‖pointField s o n k t x‖ ≤ B :=
    hu n hn k hk hk' t x (observed_region d hx).2.1.le
  obtain ⟨hm,hm'⟩ := joint_green c h₂ hg hn hk s q
  obtain ⟨ha,F,hF,hv'⟩ := hv n hn k hk
  have hb : BoundedProbe (bulk s o n k) B := by
    refine ⟨hm,?_⟩
    intro x t
    by_cases hx : x ∈ ball (0:Plane) 1
    · rw [bulk,if_pos hx]
      exact hpt x t (Or.inl (mem_ball_zero_iff.mp hx).le)
    rw [bulk,if_neg hx,norm_zero]
    exact hB.le
  refine ⟨hb,?_,?_⟩
  · have hvc : V * (K*Real.sqrt K) ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    exact (finite_volume hb ha).trans ((bulk_band (L:=V) (Real.sqrt_nonneg _) hk hk').trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hvc (inv_nonneg.mpr h₀.le))
        (Real.sqrt_nonneg _)))
  refine finite_trace (B:=B) (s:=s) (n:=n) (o:=o) hm' hF hv' ?_ ?_
  · intro z hz
    have he : 4*g.r ≤ ‖pole s z.1-pole s z.2‖ := by rw [← dist_eq_norm]; exact hz
    exact hpt _ _ (Or.inr ⟨pole_norm s _,he⟩)
  apply (le_div_iff₀ h₀).mpr
  have ht : E*K ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  exact (mul_le_mul_of_nonneg_left hk' (show 0 ≤ E from Real.sqrt_nonneg _)).trans ht

theorem lemma_5_2 (d : Collar hs γ) (hne : S.Nonempty) (hf : SmoothBound S A)
    (o : CoreOptics) (fo : OpticalFormulas H) (hn : NormalVariationFormula)
    (c : ClassicalFacts H) (h₂ : TwoOrders H) (hg : Helmholtz.HourD.Geometry S) :
    RealCoefficients d ∧
    ∃ (q : Observation) (C B : ℝ), 0 < C ∧ 0 < B ∧
      ∀ n ∈ S, ∀ k : ℝ, 1 ≤ k → Remainders d (canonicalObservationE c h₂ q) C B n k := by
  have h := real_coefficients d hne hf
  obtain ⟨q,K,C,B,_,hC,hB,hh⟩ := high_remainders d hne hf o.peano fo.sign hn fo.polar
    fo.santalo c h₂ hg fo.laws.symbols fo.laws.disk
  obtain ⟨C',B',hC',_,hl⟩ := low_remainders d h c h₂ hg q K
  refine ⟨h,q,max C C',max B B',hC.trans_le (le_max_left _ _),hB.trans_le (le_max_left _ _),?_⟩
  intro n hmem k hk
  have h₀ := zero_lt_one.trans_le hk
  rcases le_total K k with hK|hK
  · exact (hh n hmem k hK).grow h₀ hC.le (le_max_left _ _) (le_max_left _ _)
  exact (hl n hmem k hk hK).grow h₀ hC'.le (le_max_right _ _) (le_max_right _ _)

theorem lemma_5_2_actual (d : Collar hs γ) (hne : S.Nonempty) (hf : SmoothBound S A)
    (o : CoreOptics) (fo : OpticalFormulas H) (hn : NormalVariationFormula)
    (c : ClassicalFacts H) (h₂ : TwoOrders H) :
    RealCoefficients d ∧
    ∃ (q : Observation) (C B : ℝ), 0 < C ∧ 0 < B ∧
      ∀ n ∈ S, ∀ k : ℝ, 1 ≤ k → ActualRemainder d (canonicalObservationE c h₂ q) C B n k := by
  obtain ⟨h,q,C,B,hC,hB,hu⟩ :=
    lemma_5_2 d hne hf o fo hn c h₂ (Helmholtz.HourD.geometry_simple o.expand hs)
  exact ⟨h,q,C,B,hC,hB,fun n hmem k hk => (hu n hmem k hk).actual h hmem hk⟩

#print axioms lemma_5_2_actual
#print axioms low_remainders
#print axioms lemma_5_2
end Helmholtz.Simple.Upper.Uniform
end
