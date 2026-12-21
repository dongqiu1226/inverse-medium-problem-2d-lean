import SameReadings

/-! A frequency supplied by the low-band detector maximizes all the
physical representatives and every angular-basis measurement.
The compactness argument rules out the default supremum of an
unbounded real set. The same statement applies to the fixed pair. -/
noncomputable section
namespace Helmholtz.Main
open Set MeasureTheory
open scoped ContDiff Real
open Helmholtz.Data Helmholtz.HourD
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Critical Helmholtz.Critical.WFC0
open Helmholtz.Instability.P1HS
open Helmholtz.Instability.P1HS.Cone.Manuscript (hsSize)
open Angular
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
set_option maxHeartbeats 3600000
variable {ε : ℝ} {F : Forward} {L : KernelFamily} {R : Radial.Profile}

/-- The basis in this observable is allowed to depend on the frequency. -/
def peakMatrix {ι : Type} (L : KernelFamily) (x : Pair ε)
    (e : Angular.Frequency → HilbertBasis ι ℂ (Waves arc)) (k : Angular.Frequency) :=
  ‖alpha k.val‖ * hsSize (e k)
    (scatteringMatrix L (fixedMaterial x.val.1 x.property.1) k -
     scatteringMatrix L (fixedMaterial x.val.2 x.property.2) k)

theorem Unified.peak_six (u : Unified F L) (c : ClassicalFacts R)
    (x : Pair ε) {I : Set ℝ} (compact : IsCompact I) (pos : I ⊆ Ioi 0)
    {t : ℝ} (ht : t ∈ I) :
    maximum (err F x) I = err F x t ↔
      (∀ G H : Forward, ForwardProblem {x.val.1} G → ForwardProblem {x.val.2} H →
        IsGreatest (observedError G H x.val.1 x.val.2 '' I) (err F x t) ∧
          observedError G H x.val.1 x.val.2 t = err F x t) ∧
      (∀ {ι : Type} (e : Angular.Frequency → HilbertBasis ι ℂ (Waves arc)),
        IsGreatest (peakMatrix L x e '' {k : Angular.Frequency | k.val ∈ I}) (err F x t) ∧
          peakMatrix L x e ⟨t,pos ht⟩ = err F x t) := by
  have phys : ForwardProblem {n | small actual ε n} F := by
    intro n hn
    have h : ContDiff ℝ ∞ n.n := hn.1
    exact u.sectionOne.results.physical n (contDiff_infty.mp h 1)
  constructor
  · intro hm
    have bounded : BddAbove (err F x '' I) :=
      (compact.image_of_continuousOn ((err_at_positive c phys x).mono pos)).bddAbove
    have top (s : ℝ) (hs : s ∈ I) : err F x s ≤ err F x t :=
      (le_csSup bounded (mem_image_of_mem _ hs)).trans_eq hm
    constructor
    · intro G H g h
      have eq (s : ℝ) (hs : s ∈ I) :
          observedError G H x.val.1 x.val.2 s = err F x s :=
        (u.sectionOne.results.compare_readings (fixedMaterial _ x.property.1).property
          (fixedMaterial _ x.property.2).property g (mem_singleton _) h (mem_singleton _)
          (pos hs)).symm
      refine ⟨⟨⟨t,ht,eq t ht⟩,?_⟩,eq t ht⟩
      rintro _ ⟨s,hs,rfl⟩
      exact (eq s hs).trans_le (top s hs)
    · intro ι e
      have eq (k : Angular.Frequency) : peakMatrix L x e k = err F x k.val :=
        (u.measured (fixedMaterial _ x.property.1) (fixedMaterial _ x.property.2) k (e k)).2.symm
      refine ⟨⟨⟨⟨t,pos ht⟩,ht,eq ⟨t,pos ht⟩⟩,?_⟩,eq ⟨t,pos ht⟩⟩
      rintro _ ⟨k,hk,rfl⟩
      exact (eq k).trans_le (top k.val hk)
  · intro h
    have g : ForwardProblem {x.val.1} F := by
      intro n hn
      rw [mem_singleton_iff.mp hn]
      exact phys _ x.property.1.1
    have f : ForwardProblem {x.val.2} F := by
      intro n hn
      rw [mem_singleton_iff.mp hn]
      exact phys _ x.property.2.1
    have hg : IsGreatest (err F x '' I) (err F x t) := (h.1 F F g f).1
    exact le_antisymm (csSup_le ⟨_,hg.1⟩ hg.2) (le_csSup ⟨_,hg.2⟩ hg.1)

#print axioms Unified.peak_six
end Helmholtz.Main
end

