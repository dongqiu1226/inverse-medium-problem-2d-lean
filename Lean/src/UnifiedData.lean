import FinishStatements

/-! Class C, main.tex 139–165, 193–214, 254–277, 298–347.
One coefficient, one physical map and one comparison rule for all chapters.
Agreement is asserted only at positive frequencies. -/
noncomputable section
namespace Helmholtz.Main
open Set MeasureTheory
open Helmholtz.Data Helmholtz.HourD
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Simple.Diff.Regularization (differentiableMedia)
open scoped ContDiff

/-- Two independently measured representatives. The diagonal is Data.mismatch. -/
def observedError (G H : Forward) (m n : Medium) (k : ℝ) :=
  ‖G m k - H n k‖

variable {S U : Set Medium} {F G H : Forward} {m n : Medium} {k : ℝ}

/-- The ambient L² and L∞ representatives are fixed by the physical coefficient. -/
theorem same_coefficient : m.n = n.n ↔ m = n :=
  ⟨Helmholtz.P1S5Prior.medium_eq,fun h => congrArg Medium.n h⟩

theorem observed_self (F : Forward) (m n : Medium) :
    observedError F F m n = mismatch F m n := rfl

theorem Paper.reading (P : Paper F) (hm : m ∈ differentiableMedia)
    (h : ForwardProblem S G) (hs : m ∈ S) (hk : 0 < k) : F m k = G m k := by
  have single : ForwardProblem {m} G := by
    rintro a ha
    rw [mem_singleton_iff.mp ha]
    exact h m hs
  exact P.unique {m} (singleton_subset_iff.mpr hm) G single m (mem_singleton m) k hk

theorem Paper.compare_readings (P : Paper F)
    (hm : m ∈ differentiableMedia) (hn : n ∈ differentiableMedia)
    (g : ForwardProblem S G) (sm : m ∈ S) (h : ForwardProblem U H) (un : n ∈ U)
    (hk : 0 < k) : mismatch F m n k = observedError G H m n k := by
  rw [mismatch,observedError,P.reading hm g sm hk,P.reading hn h un hk]

theorem Paper.positive_error (P : Paper F) (hm : m ∈ differentiableMedia)
    (hn : n ∈ differentiableMedia) {Y : Radial.Profile} (c : ClassicalFacts Y) :
    ContinuousOn (mismatch F m n) (Ioi 0) :=
  ((forward_continuous c P.physical hm hm).sub
    (forward_continuous c P.physical hn hn)).norm

/-- No boundedness hypothesis on the image of a positive compact window. -/
theorem Paper.compact_window (P : Paper F) {Y : Radial.Profile} (c : ClassicalFacts Y)
    (hm : m ∈ differentiableMedia) (hn : n ∈ differentiableMedia)
    {I : Set ℝ} (hc : IsCompact I) (hi : I.Nonempty) (hp : I ⊆ Ioi 0) :
    IntegrableOn (mismatch F m n) I ∧
    ∃ k ∈ I, maximum (mismatch F m n) I = mismatch F m n k ∧
      ∀ t ∈ I, mismatch F m n t ≤ mismatch F m n k := by
  have he := (P.positive_error hm hn c).mono hp
  obtain ⟨k,hk,hmax⟩ := hc.exists_isMaxOn hi he
  refine ⟨he.integrableOn_compact hc,k,hk,?_,fun _ ht => hmax ht⟩
  exact le_antisymm
    (csSup_le (hi.image _) (by rintro _ ⟨t,ht,rfl⟩; exact hmax ht))
    (le_csSup (hc.image_of_continuousOn he).bddAbove (mem_image_of_mem _ hk))

#print axioms same_coefficient
#print axioms observed_self
#print axioms Paper.reading
#print axioms Paper.compare_readings
#print axioms Paper.positive_error
#print axioms Paper.compact_window
end Helmholtz.Main
end
