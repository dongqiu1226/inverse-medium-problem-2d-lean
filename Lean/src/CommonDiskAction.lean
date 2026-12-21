import LensB8

noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
open _root_.Helmholtz.Instability.P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open RigidStrip (smooth_sequence)
variable {A B : Op ℂ LocalOp} {t : ℕ → ℝ}

theorem compact_action_unique (p : UncutPairing A) (q : UncutPairing B)
    {s : ℝ} (hs : 0 < s) {a : Slice ℂ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    realOp A s a = realOp B s a := by
  apply ContinuousLinearMap.ext
  refine congrFun (test_dense.equalizer (realOp A s a).continuous (realOp B s a).continuous ?_)
  funext g
  apply test_eq test_dense
  intro f
  simp only [Function.comp_apply]
  rw [p s hs _ (smooth_sequence ha hc),q s hs _ (smooth_sequence ha hc)]

theorem same_front (p : UncutPairing A) (q : UncutPairing B)
    (ht : ∀ i, 0 < t i) (v : ℕ → X) : WF A t v = WF B t v := by
  ext x
  change (¬ ∃ a : Slice ℂ, ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ a x ≠ 0 ∧
    Negligible t (fun i => realOp A (t i) a (v i))) ↔
    (¬ ∃ a : Slice ℂ, ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ a x ≠ 0 ∧
    Negligible t (fun i => realOp B (t i) a (v i)))
  apply not_congr
  constructor
  · rintro ⟨a,h,c,e,n⟩
    exact ⟨a,h,c,e,by simp_rw [compact_action_unique q p (ht _) h c]; exact n⟩
  · rintro ⟨a,h,c,e,n⟩
    exact ⟨a,h,c,e,by simp_rw [compact_action_unique p q (ht _) h c]; exact n⟩

theorem transfer_localization (p : UncutPairing A) (q : UncutPairing B)
    (h : Localization A) : Localization B := by
  intro t ht hs hz v hv x hx
  rw [same_front q p ht]
  exact h t ht hs hz v hv x hx

theorem transfer_pseudolocal (p : UncutPairing A) (q : UncutPairing B)
    (h : Pseudolocal A) : Pseudolocal B := by
  intro t ht hs hz v hv a ha hc
  simp_rw [same_front q p ht,compact_action_unique q p (ht _) ha hc]
  exact h t ht hs hz v hv a ha hc

theorem transfer_unit (p : UncutPairing A) (q : UncutPairing B)
    (h : UnitCutoff A) : UnitCutoff B := by
  intro t ht hs hz v hv a ha hc x hx he
  simp_rw [same_front q p ht,compact_action_unique q p (ht _) ha hc]
  exact h t ht hs hz v hv a ha hc x hx he

theorem transfer_infinity (p : UncutPairing A) (q : UncutPairing B)
    (h : InfinityPrinciple A) : InfinityPrinciple B := by
  refine ⟨h.elliptic,?_⟩
  intro t ht hs hz v hv a ha hc
  simp_rw [compact_action_unique q p (ht _) ha hc]
  exact h.compact t ht hs hz v hv a ha hc

theorem transfer_local (p : UncutPairing A) (q : UncutPairing B)
    (h : LeftLocal A) : LeftLocal B := by
  refine ⟨h.infinity,h.compact,?_⟩
  intro D hd t ht T g hg hk u hu
  simp_rw [same_front q p ht.1]
  exact h.support D hd t ht T g hg hk u hu

theorem transfer_support (p : UncutPairing A) (q : UncutPairing B)
    (h : WeylSupport A) : WeylSupport B := by
  intro M bg t ht hs hz a ha hc v g f hv hg hf hvG
  simp_rw [compact_action_unique q p (ht _) ha hc,same_front q p ht]
  exact h M bg t ht hs hz a ha hc v g f hv hg hf hvG

#print axioms same_front
#print axioms transfer_support
end Helmholtz.Instability.P1HS.Cone.WFC1.OffWindow
end
