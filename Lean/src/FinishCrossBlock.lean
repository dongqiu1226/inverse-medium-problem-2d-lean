import FinishCrossMain

/-! Class C, main.tex 755–767. Read the annular estimate for the
original physical contrasts and arbitrary independent observations.
The continuous symbol may be complex. The actual squared mismatch is
integrated over a continuous interval, including the endpoints. -/
noncomputable section
namespace Helmholtz.Main
open Set MeasureTheory
open Helmholtz.Data
open Helmholtz.HourD
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Nontrapping (contrast window mediumProfile quarterClosed negativeNorm)
open Helmholtz.Nontrapping.LongChain (Op SymbolOf)
open Helmholtz.Nontrapping.ShellGain.Annulus (Annular)
set_option maxHeartbeats 2800000

def PhysicalBlocks :=
  ∀ S : Set Medium, FamilyHypotheses S FullC11 ∨ FamilyHypotheses S PlaneH52 →
    ∀ φ : Plane → ℂ, Continuous φ → HasCompactSupport φ →
      tsupport φ ⊆ {ξ | 1/2 < ‖ξ‖ ∧ ‖ξ‖ < 4} →
      ∃ (T : ℝ → Op) (a b C d L : ℝ), SymbolOf T φ ∧
        0 < a ∧ a < b ∧ 0 < C ∧ 0 < d ∧ 0 < L ∧
        ∀ m ∈ S, ∀ n ∈ S, ∀ h, 0 < h → h < d →
        ∀ G H : Forward, ForwardProblem {m} G → ForwardProblem {n} H →
        let e := observedError G H m n
        IntegrableOn (fun k => e k ^ 2) (Icc (a/h) (b/h)) ∧
        ‖T h (contrast m n)‖ ≤ C * Real.sqrt h * window e a b h +
          C * Real.sqrt h * (quarterClosed (mediumProfile m n) (L/h) +
            negativeNorm (mediumProfile m n))

theorem Paper.physical_blocks {F : Forward} {Y : Radial.Profile}
    (P : Paper F) (facts : ClassicalFacts Y) : PhysicalBlocks := by
  intro S prior φ hp hk hs
  have ann : Annular φ := by
    intro ξ hx
    obtain ⟨h₁,h₂⟩ := hs (subset_tsupport φ (show ξ ∈ Function.support φ from hx))
    exact ⟨h₁.le,h₂.le⟩
  have rates : ∃ s r q : ℝ, PaperRates S F s r q := by
    rcases prior with h|h
    · obtain ⟨a,b,M,ha,hM,hb,hn,hp⟩ := family_c11.mp h
      exact ⟨2,4/5,2,(P.nontrapping S a b M ha hb (escapes_of_limits hb hn) hM).1
        (fun n h => (prior_c11 hM).mpr (hp n h))⟩
    obtain ⟨a,b,M,ha,hM,hb,hn,hp⟩ := h
    exact ⟨5/2,3/4,3/2,(P.nontrapping S a b M ha hb (escapes_of_limits hb hn) hM).2
      (fun n h => (prior_h52 hM).mpr (hp n h))⟩
  obtain ⟨s,r,q,rates⟩ := rates
  obtain ⟨T,a,b,C,d,L,hT,ha,hb,hC,hd,hL,hest⟩ := rates.proposition_4_1 hp hk ann
  refine ⟨T,a,b,C,d,L,hT,ha,hb,hC,hd,hL,?_⟩
  intro m hm n hn h hh hu G H g t
  obtain ⟨_,_,_,_,_,reg,_⟩ := rates.geometry
  have hpos (k : ℝ) (hk : k ∈ Icc (a/h) (b/h)) := (div_pos ha hh).trans_le hk.1
  have hc : ContinuousOn (observedError G H m n) (Icc (a/h) (b/h)) :=
    ((forward_continuous facts g (mem_singleton _) (reg m hm).1).sub
      (forward_continuous facts t (mem_singleton _) (reg n hn).1)).norm.mono (fun _ hk => hpos _ hk)
  have heq : window (mismatch F m n) a b h = window (observedError G H m n) a b h := by
    unfold window
    apply congrArg Real.sqrt
    apply congrArg (h * ·)
    apply setIntegral_congr_fun measurableSet_Icc
    intro k hmem
    exact congrArg (fun e : ℝ => e^2) (P.compare_readings (reg m hm).1 (reg n hn).1 g (mem_singleton m)
      t (mem_singleton n) (hpos k hmem))
  have he := hest m hm n hn h hh hu
  rw [heq] at he
  exact ⟨(hc.pow 2).integrableOn_compact isCompact_Icc,he⟩

#print axioms Paper.physical_blocks
end Helmholtz.Main
end
