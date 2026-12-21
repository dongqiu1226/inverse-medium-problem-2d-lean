import Helmholtz.P1S4LineGeom
import Helmholtz.P1S4FlatCore
import Helmholtz.P1S4ShortOne

/-! Lemma 4.4, C. An unconditional instance for flat metrics.
The coefficients may vary with h. Neither a rapid product estimate
nor a propagation assertion is required. -/
noncomputable section
open Set Filter Topology MeasureTheory
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Regular Helmholtz.P1S4Profile Helmholtz.P1S4Phase
open Helmholtz.P1ShortJoin Helmholtz.P1S4Short
open scoped Real
namespace Helmholtz.P1S4Actual

variable {m n : ℝ → Plane → ℝ} {χ : ℝ → ℝ} {b d : Symbol} {l R c : ℝ}

def Flat (m : ℝ → Plane → ℝ) :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ a, m h = fun _ => a

theorem flat_gain (hm : Smoothing m) (hf : Flat m) (hb : Pure b) (H : Profile χ) :
    Gain m b (core m b χ) := by
  obtain ⟨u,_,hu,_,h₁⟩ := hm.1
  intro R hR ε he N
  obtain ⟨C,hC,h₂⟩ := bounds hb.smooth H.smooth hb.compact hu
    (by positivity : 0 < (ε/4)^2) N
  refine ⟨(2*π)^N * (2^N*C),by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,h₁,hf] with h hh h₃ h₄ x y t hd hs
  obtain ⟨a,ha⟩ := h₄
  have hu' : u ≤ a := by simpa only [ha] using (h₃.2 x).1
  have hp := hu.trans_le hu'
  rw [ha] at hs
  rw [flat_core hp ha hh hb H]
  let z := h⁻¹ • (x-y)
  have hL := size_pos t z
  have hw := pow_le_pow_left₀ (weight_pos hh _ _ _).le (weight_flat hh x y t) N
  rw [mul_pow] at hw
  refine (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  obtain ⟨hb',hc⟩ := h₂ a hu' x z t
  rcases le_total (size t z) 2 with h|h
  · exact mul_le_mul (pow_le_pow_left₀ hL.le h N) hb' (norm_nonneg _) (by positivity)
  rw [mul_comm]
  exact (hc (hs.flat_far hh he h)).trans
    (le_mul_of_one_le_left hC.le (one_le_pow₀ (by norm_num)))

theorem flat_short (hm : Smoothing m) (hn : Smoothing n) (hw : Cutoffs b d χ l R c)
    (hp : tsupport χ ⊆ Ioi 0) (hf : Flat m) (hg : Flat n) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ e f : Symbol, Pure e → Pure f →
    ∀ L : Plane → ℂ, Continuous L → HasCompactSupport L →
    ∀ ω : ℝ → ℂ, ContDiff ℝ 1 ω → HasCompactSupport ω → ω 0 = 1 →
    (∀ s, ω s ≠ 0 → |s| ≤ τ) →
    ShortGoal m n b d χ (integralOp (two m n b d e f χ ω))
      (integralOp (restricted m n b d χ L ω)) (quantization (fun y => L y^2)) := by
  have H : Profile χ := ⟨hw.χSmooth,hw.χCompact,hp⟩
  exact short_one hm hn hw hp (flat_gain hm hf ⟨hw.bSmooth,hw.bCompact⟩ H)
    (flat_gain hn hg ⟨hw.dSmooth,hw.dCompact⟩ H)

#print axioms flat_gain
#print axioms flat_short
end Helmholtz.P1S4Actual
end
