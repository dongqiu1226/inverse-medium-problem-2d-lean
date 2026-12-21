import FinishB1Set
import HourEGreen
import HourDSimple

noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set MeasureTheory Metric
open Helmholtz.Data (Medium Plane)
open Helmholtz.HourD (ClassicalFacts)
open Helmholtz.Interfaces (SimpleFamily)
open Helmholtz.Simple.Diff.Smoothing (SmoothBound)
open Helmholtz.Paper.WKB (TwoOrders recovered_expansion)
open Helmholtz.Simple.Upper.Uniform (layout reference_times real_coefficients pair_ball
  Remainders boundaryBase boundaryCorrection)
open Helmholtz.Simple.PhaseLift.Single
open Defect Defect.Cone
open scoped Real ContDiff
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {S : Set Medium} {hs : SimpleFamily S} {H : Radial.Profile}
    {γ A β ε : ℝ} {l : ℕ}

open Helmholtz.Simple.PhaseLift (Phase Signal)
open Helmholtz.Simple.OpticalComparison (period)
def Expansion54 (s : Survey) (S : Set Medium) (m : ℝ) (o : Observation) (k₀ : ℝ) :=
  o.ρ ≤ s.b-1 ∧ m = order o.degree o.β ∧
  (∀ a ∈ S, ∀ b ∈ S, PhaseLift.Regular (timeGap s a b) o.M ∧
    HolderTop (timeGap s a b) (o.degree+1) o.β o.H ∧ ∀ x y, |timeGap s a b x y| ≤ o.W) ∧
  ∀ n ∈ S, ∀ k : ℝ, k₀ ≤ k →
    ∃ (A r : Phase) (R : Signal),
      expansionOn (Helmholtz.Simple.PhaseLift.Single.separated s.b o.ρ) k o.c o.B
        (times s n) A r (nearObservation o.green n s.b k) R ∧
      remBound (period s.b) k o.C (Helmholtz.Simple.PhaseLift.Single.separated s.b o.ρ) R


theorem expansion54_from_bound (d : Collar hs γ) (hne : S.Nonempty)
    (hf : SmoothBound S A) (c : ClassicalFacts H) (h₂ : TwoOrders H)
    (hg : Helmholtz.HourD.Geometry S)
    (hr : S ⊆ Diff.regular l β ε) (hb : 0 < β) (hu : β ≤ 1) (hm : 5 ≤ (l:ℝ)+β)
    (q : Observation) (K C U : ℝ)
    (hrem : ∀ n ∈ S, ∀ k : ℝ, K ≤ k → Remainders d (canonicalObservationE c h₂ q) C U n k) :
    ∃ o : Observation, o.green = chosenGreenE c h₂ ∧
      Expansion54 (reference d) S ((l:ℝ)+β) o K := by
  obtain ⟨p,hp',hreg,htop⟩ := reference_times d hne hf hr hb hu hm
  obtain ⟨φ,a,b,c₀,hc,_,_,hb',h⟩ := real_coefficients d hne hf
  obtain ⟨B,_,hB⟩ := hb'.step.1
  obtain ⟨_,M,_,_,_,hM,_⟩ := hg
  let s := reference d
  let v := enlarged s p M
  let o : Observation := {v with
    c := c₀
    B := B
    C := C
    ρ := 4*(layout d).r
    hc := hc
    hρ := mul_pos (by norm_num) (layout d).small
    green := chosenGreenE c h₂ }
  refine ⟨o,rfl,?_,hp',?_,?_⟩
  · change 4*(γ/16) ≤ 1+γ-1
    linarith [d.pos]
  · intro a ha b hb''
    refine ⟨?_,?_,?_⟩
    · rw [relative]
      exact regular_sub (hreg a ha) (hreg b hb'')
    · rw [relative]
      exact holder_sub (htop a ha) (htop b hb'')
    have ceiling (n : Medium) (h₀ : n ∈ S) : Rigidity.ceilingAt s.b (M+1) n.n := by
      intro x _
      linarith [(le_abs_self _).trans ((hM n h₀).2.2 x)]
    exact Rigidity.gap_bound (s.hd.trans s.hb) (collar a s.b) (collar b s.b)
      (ceiling a ha) (ceiling b hb'')
  intro n hn k hk
  let i : S := ⟨n,hn⟩
  let g := layout d
  have bounds (z : ℝ × ℝ) (hz : z ∈ Helmholtz.Simple.PhaseLift.Single.separated s.b (4*g.r)) :
      c₀ ≤ boundaryBase s n z.1 z.2 ∧ |boundaryCorrection s n z.1 z.2| ≤ B := by
    have hv : 4*g.r ≤ ‖pole s z.1-pole s z.2‖ := by rw [← dist_eq_norm]; exact hz
    have hp : Uniform.ObservationPair d (pole s z.1) z.2 := Or.inr ⟨pole_norm s _,hv⟩
    obtain ⟨_,h₀,ha,ht,_⟩ := h i _ _ hp
    have hj := pair_ball ((pole_norm s z.2).trans_lt (Recorded.size g))
      ((pole_norm s z.1).trans_lt (Recorded.size g))
    have h₁ : |b i (pole s z.2,pole s z.1)| ≤ B := by simpa using hB i _ hj
    rw [ht] at h₁
    exact ⟨h₀.trans_eq ha,h₁⟩
  refine ⟨boundaryBase s n,boundaryCorrection s n,_,?_,(hrem n hn k hk).2.2⟩
  exact recovered_expansion (fun z hz => (bounds z hz).1) (fun z hz => (bounds z hz).2)

#print axioms expansion54_from_bound
end Helmholtz.Simple.Upper.Incoming.Boundary
end


