import HourDRowGain
import HourDPhysicalPrior

/-!
The four hypotheses of the measured H^{5/2} comparison in §4.7.
All sources have the true sharp cutoff. The interior observation radius
is separate from the support of the perturbation.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.Nontrapping.AngularRows (ColumnBound)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
namespace Helmholtz.HourD

variable {G : Set Medium} {D : Operators} {a b L h S k k₀ A B C Q M P d : ℝ}
  {n m p q : Medium}

def L2Perturbation (n m : Medium) (h Q : ℝ) : Prop :=
  ∃ w : Space, (∀ᵐ x : Plane, w x = ((m x-n x:ℝ):ℂ)) ∧
      ‖w‖ ≤ Q*(radius h)^(5/2:ℝ)

theorem L2Perturbation.source (hp : L2Perturbation n m h Q) : sourcePrior n m h Q :=
  Or.inr hp

theorem physical_perturbation {μ : Measure Plane} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1) (hp : 0 ≤ P) (hh : 0 < h)
    {u : Data.Medium} (hu : Nontrapping.PhysicalPrior.Sobolev (5/2) P u)
    (hM : ∀ x, |u.n x| ≤ M) :
    L2Perturbation u.n (smoothAt μ u.n h) h (3*P) :=
  mollify_h52_radius forward_compact hμ (R := 1) ⟨u.cont,hM,exterior u⟩
    (physical_sobolev hp hu) (r := radius h) (Real.rpow_nonneg hh.le _)

theorem sobolev_input (hc : PhysicalCuts D G S) (hb : BoundedCuts D G S k₀ A)
    (he : ∀ n ∈ G, Eligible d n) (hn : n ∈ G) (hm : m ∈ G)
    (hk : 0 < k) (hk₀ : k₀ ≤ k) (hL : 3/2 ≤ L) (hS : L < S)
    (hp : L2Perturbation n m h Q) (hg : RowGains h L C (D.r n k) (D.r m k)) :
    SobolevInput h k L A C Q (D.r n k) (D.r m k) := by
  obtain ⟨w,hw,hq⟩ := hp
  have htn := hc.total n hn k hk
  have htm := hc.total m hm k hk
  have hen := he n hn
  have hem := he m hm
  have hs := hL.trans_lt hS
  have hsrc (g : CircleL2) := source_representative hen.2.2 hem.2.2 hen.1.continuous
    hem.1.continuous htm (cut_agrees (hc.cut m hm k hk) hs g)
  refine ⟨hg.original,hg.smooth,n,m,D.U n k,D.U m k,3/2,D.R n k,w,
    hb.restriction n hn k hk₀ _ _ hs hS,hb.resolvent n hn k hk₀,htn,htm,
    fun x _ => hc.angular m hm k hk x,fun x _ => hc.angular n hn k hk x,hw,hq,?_,?_,?_⟩
  · intro x hx
    exact (hem.2.2 x (hL.trans_lt hx)).trans (hen.2.2 x (hL.trans_lt hx)).symm
  · intro g
    obtain ⟨_,_,_,ht⟩ := hsrc g
    exact ht
  · intro g
    obtain ⟨f,hf,_⟩ := hsrc g
    exact ⟨f,hf⟩

def BandGains (D : Operators) (n m : Medium) (a b h L C : ℝ) :=
  ∀ k ∈ Icc (a/h) (b/h), RowGains h L C (D.r n k) (D.r m k)

theorem band_gains (hc : PhysicalCuts D G S) (hb : BoundedCuts D G S k₀ C)
    (he : ∀ n ∈ G, Eligible d n) (hn : n ∈ G) (hm : m ∈ G)
    (ha : 0 < a) (hh : 0 < h) (hu : h ≤ 1) (ht : k₀ ≤ a/h)
    (hL : 3/2 ≤ L) (hS : L+1+1 < S)
    (hB : 0 ≤ B) (hQ : 0 ≤ Q) (hA : 0 ≤ A) (hP : 0 ≤ P)
    (hM : ∀ x, |n x| ≤ M) (hp : sourcePrior n m h Q)
    (hi : flatInterior (L+1) A) (he' : scaledEmbedding (L+1) P)
    (hs : ∀ k ∈ Icc (a/h) (b/h), ∀ x, ‖x‖ ≤ L → ‖D.r m k x‖ ≤ B) :
    BandGains D n m a b h L (rowCost a B C (gainH2 A M b C (sourceCost Q C B a)) P) := by
  intro k hk
  exact row_gains hc hb he hn hm ha hh hu ((div_pos ha hh).trans_le hk.1)
    (ht.trans hk.1) (by rw [mul_comm]; exact (div_le_iff₀ hh).mp hk.1)
    (by rw [mul_comm]; exact (le_div_iff₀ hh).mp hk.2) hL hS hB hQ hA hP
    hM hp hi he' (hs k hk)

theorem two_inputs (hc : PhysicalCuts D G S) (hb : BoundedCuts D G S k₀ A)
    (he : ∀ n ∈ G, Eligible d n) (hn : n ∈ G) (hm : m ∈ G) (hp : p ∈ G) (hq : q ∈ G)
    (ha : 0 < a) (hh : 0 < h) (ht : k₀ ≤ a/h)
    (hL : 3/2 ≤ L) (hS : L < S) (h₁ : L2Perturbation n m h Q) (h₂ : L2Perturbation p q h Q)
    (hg : BandGains D n m a b h L C) (hg' : BandGains D p q a b h L C) :
    ∀ k ∈ Icc (a/h) (b/h),
      SobolevInput h k L A C Q (D.r n k) (D.r m k) ∧
      SobolevInput h k L A C Q (D.r p k) (D.r q k) ∧
      ColumnBound (diskRow L (D.r n k)) (C*h^(1/2:ℝ)) ∧
      ColumnBound (diskRow L (D.r q k)) (C*h^(1/2:ℝ)) := by
  intro k hk
  have hpos := (div_pos ha hh).trans_le hk.1
  have hk₀ := ht.trans hk.1
  exact ⟨sobolev_input hc hb he hn hm hpos hk₀ hL hS h₁ (hg k hk),
    sobolev_input hc hb he hp hq hpos hk₀ hL hS h₂ (hg' k hk),
    (hg k hk).oldColumn,(hg' k hk).newColumn⟩

#print axioms physical_perturbation
#print axioms band_gains
#print axioms two_inputs
end Helmholtz.HourD
end
