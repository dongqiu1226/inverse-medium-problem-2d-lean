import NextA1CutNorm

/-!
In the physical time convention the short branch with two broad
incoming momentum cutoffs agrees to arbitrary order with the restricted
branch. No assumption about propagation of the product is needed.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early

open Set MeasureTheory Filter
open scoped Topology Real ContDiff
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap (trim)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball volumeFactor)
open Helmholtz.P1S4Actual
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.Interfaces (Smoothing)
open Helmholtz.P1S4Short (cut)
open EscapeGraph (integralRep)

variable {h D T S : ℝ} {m n : ℝ → Plane → ℝ} {χ a : ℝ → ℝ}
    {l : Plane → ℝ} {b d L N : Symbol}

def pairedOp (m n : ℝ → Plane → ℝ) (b d L N : Symbol) (χ a : ℝ → ℝ)
    (l : Plane → ℝ) :=
  integralOp (two m n b d (trim l L) (trim l N) χ (cyclic a))

theorem short_pair (hm : Smoothing m) (hn : Smoothing n) (H : Profile χ)
    (hb : Pure b) (hd : Pure d) (hL : Pure L) (hN : Pure N)
    (hs : ∀ x ∈ footprint b, ‖x‖+1 ≤ S) (hs' : ∀ x ∈ footprint d, ‖x‖+1 ≤ S)
    (hl : plateau l (3/2) 2) (hw : Broad m χ T S L) (hw' : Broad n χ T S N)
    (ha : ContDiff ℝ 1 a) (ht : ∀ t, a t ≠ 0 → |t| ≤ T) (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      ‖restrictedOp m n b d χ a l h - pairedOp m n b d L N χ a l h‖ ≤ D*h^k := by
  have hc := Complex.continuous_ofReal.comp hl.1.continuous
  have hneg : Continuous (Neg.neg : ℝ → ℝ) := continuous_id.neg
  have he := Late.trim_pure hl.1 hL
  have hf := Late.trim_pure hl.1 hN
  have hu := (core_freezing hm H hb).1
  have hv := (core_freezing hn H hd).1
  obtain ⟨D,hD,hg⟩ := product_gain hm hn H hb hd hL hN hs hs' hl hw hw' (k+1)
  have hω := timeMass.nonneg (cyclic a)
  have hS : 0 ≤ volumeFactor S := norm_nonneg _
  refine ⟨timeMass (cyclic a)*D*volumeFactor S+1,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,hg,hu,hu.continuous hc continuous_id,
    hv.continuous hc hneg,hu.support hb (mask_compact hl) id,paired_cont hm H hb he continuous_id,
    paired_cont hn H hd hf hneg,paired_support hb he m χ id]
    with s h₀ hg hu hu₁ hv₁ hs₁ hu₂ hv₂ hs₂
  have hh : 0 < s := h₀
  refine (cut_norm (k:=k) (S:=S) hh hD.le hu₁ hv₁ hs₁ hu₂ hv₂ hs₂
    (cyclic_cont ha).continuous (cyclic_compact ht) ?_ ?_).trans ?_
  · intro t ht' x
    exact hg t (ht _ (fun hz => ht' (by simp [cyclic,hz]))) x
  · intro x hx y t
    have hx' : x ∉ footprint b := fun h => hx (mem_ball.mpr (by linarith [hs x h]))
    exact ⟨by simp [twist,hu.2.support hu.1 hx'],by simp [Helmholtz.P1S4Actual.paired,hb.fixed_zero hh hx']⟩
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

theorem paired_action (hm : Smoothing m) (hn : Smoothing n) (H : Profile χ)
    (hb : Pure b) (hd : Pure d) (hL : Pure L) (hN : Pure N)
    (hl : plateau l (3/2) 2) (ha : ContDiff ℝ 1 a)
    (ht : ∀ t, a t ≠ 0 → |t| ≤ T) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      integralRep (pairedOp m n b d L N χ a l h)
        (fun x y => piece h T a (fieldKernel m b L χ h) (fieldKernel n d N χ h) x y *
          maskSq l y) := by
  filter_upwards [self_mem_nhdsWithin,short_action hm hn H hb hd (Late.trim_pure hl.1 hL)
    (Late.trim_pure hl.1 hN) ha ht] with s hh hg
  have he : piece s T a (fieldKernel m b (trim l L) χ s) (fieldKernel n d (trim l N) χ s) =
      (fun x y => piece s T a (fieldKernel m b L χ s) (fieldKernel n d N χ s) x y *
        maskSq l y) := by
    funext x y
    rw [piece,piece,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with t
    rw [pieceIntegrand,pieceIntegrand,Late.trim_field hl.1 hL hh,Late.trim_field hl.1 hN hh]
    unfold maskSq
    ring
  rw [← he]
  exact hg

end Helmholtz.Nontrapping.ShellGain.Early
end
