import Helmholtz.P1S4GainProduct
import Helmholtz.P1S4GainPaired

/-! Lemma 4.4, C. The actual short-time operator result
from unrestricted single-factor propagation alone. Both rapid
product estimates and the time radius are consequences. -/
noncomputable section
open Set Filter Topology MeasureTheory
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Profile Helmholtz.P1S4Regular
open Helmholtz.P1ShortJoin Helmholtz.P1S4Short
namespace Helmholtz.P1S4Actual

variable {m n : ℝ → Plane → ℝ} {χ : ℝ → ℝ} {b d : Symbol} {l R c : ℝ}

theorem short_one (hm : Smoothing m) (hn : Smoothing n) (hw : Cutoffs b d χ l R c)
    (hp : tsupport χ ⊆ Ioi 0) (h₁ : Gain m b (core m b χ)) (h₂ : Gain n d (core n d χ)) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ e f : Symbol, Pure e → Pure f →
    ∀ L : Plane → ℂ, Continuous L → HasCompactSupport L →
    ∀ ω : ℝ → ℂ, ContDiff ℝ 1 ω → HasCompactSupport ω → ω 0 = 1 →
    (∀ s, ω s ≠ 0 → |s| ≤ τ) →
    ShortGoal m n b d χ (integralOp (two m n b d e f χ ω))
      (integralOp (restricted m n b d χ L ω)) (quantization (fun y => L y^2)) := by
  have H : Profile χ := ⟨hw.χSmooth,hw.χCompact,hp⟩
  have hb : Pure b := ⟨hw.bSmooth,hw.bCompact⟩
  have hd : Pure d := ⟨hw.dSmooth,hw.dCompact⟩
  obtain ⟨τ,hτ,ha⟩ := gain_product hm hn hw
  refine ⟨τ,hτ,?_⟩
  intro e f he hf L hl hlk ω hω hωk hzero ht
  refine short_actual hm hn hw hp he hf hl hlk hω hωk hzero ?_ ?_
  · exact ha _ _ (paired_clamp m χ hb he) (paired_bound m hb he H) (paired_bound n hd hf H)
      (h₁.paired hm hb he H) (h₂.paired hn hd hf H) ω hω.continuous hωk ht
  exact ha _ _ (twist_clamp hm H hb hlk)
    (twist_bound (core_freezing hm H hb).2.1 hl hlk id)
    (twist_bound (core_freezing hn H hd).2.1 hl hlk id)
    (h₁.twist hl hlk) (h₂.twist hl hlk) ω hω.continuous hωk ht

#print axioms short_one
end Helmholtz.P1S4Actual
end
