import Helmholtz.P1S4Paired
import Helmholtz.P1S4Quantized

/-! Lemma 4.4, C. The actual short-time statement reduced to
the two rapid product estimates. No quantization formula, kernel
representation, pointwise bound or freezing comparison is assumed. -/
noncomputable section
open Set Filter Topology MeasureTheory
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Resolvent Helmholtz.P1S4Profile Helmholtz.P1S4Regular
open Helmholtz.P1ShortJoin Helmholtz.P1S4Short
open scoped Real
namespace Helmholtz.P1S4Actual

def restricted (m n : ℝ → Plane → ℝ) (b d : Symbol) (χ : ℝ → ℝ)
    (L : Plane → ℂ) (ω : ℝ → ℂ) :=
  cut ω (twist id L (core m b χ)) (twist Neg.neg L (core n d χ))

def two (m n : ℝ → Plane → ℝ) (b d e f : Symbol) (χ : ℝ → ℝ) (ω : ℝ → ℂ) :=
  cut ω (paired m b e χ id) (paired n d f χ Neg.neg)

variable {m n : ℝ → Plane → ℝ} {χ : ℝ → ℝ} {b d e f : Symbol} {L : Plane → ℂ}
    {l R c : ℝ} {ω : ℝ → ℂ}

theorem short_actual (hm : Smoothing m) (hn : Smoothing n) (hw : Cutoffs b d χ l R c)
    (hp : tsupport χ ⊆ Ioi 0) (he : Pure e) (hf : Pure f)
    (hl : Continuous L) (hlk : HasCompactSupport L)
    (hω : ContDiff ℝ 1 ω) (hωk : HasCompactSupport ω) (hzero : ω 0 = 1)
    (h₁ : rapid (two m n b d e f χ ω)) (h₂ : rapid (restricted m n b d χ L ω)) :
    ShortGoal m n b d χ (integralOp (two m n b d e f χ ω))
      (integralOp (restricted m n b d χ L ω)) (quantization (fun y => L y^2)) := by
  have H : Profile χ := ⟨hw.χSmooth,hw.χCompact,hp⟩
  have hb : Pure b := ⟨hw.bSmooth,hw.bCompact⟩
  have hd : Pure d := ⟨hw.dSmooth,hw.dCompact⟩
  have hA := paired_cont hm H hb he continuous_id
  have hB := paired_cont hn H hd hf continuous_neg
  have hr := represents_cut hA hB hω.continuous hωk (paired_support hb he m χ id)
  obtain ⟨ha,h₃,h₄⟩ := core_freezing hm H hb
  obtain ⟨hz,h₅,h₆⟩ := core_freezing hn H hd
  have hu := ha.continuous hl continuous_id
  have hv := hz.continuous hl continuous_neg
  have hs := represents_cut hu hv hω.continuous hωk (ha.support hb hlk id)
  have hL : HasCompactSupport (fun y => L y^2) := by
    simp only [sq]
    exact hlk.mul_left
  have hQ := principal_quantization hm hn hw (hl.pow 2) hL
  exact P1S4Short.short hm hn hw hl hlk hω hωk hzero _ _ _ hQ _ _ _ h₁ hr h₂ hs
    (time_cut hu hv hω.continuous) (twist_bound h₃ hl hlk id)
    (twist_bound h₅ hl hlk Neg.neg) (twist_close h₄ hl hlk (σ:=id) (fun _ => rfl))
    (twist_close h₆ hl hlk (σ:=Neg.neg) norm_neg)

#print axioms short_actual
end Helmholtz.P1S4Actual
end
