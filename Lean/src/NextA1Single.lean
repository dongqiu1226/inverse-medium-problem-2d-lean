import NextA1Bridge
import NextA2Model

/-!
A single patch of the actual normal operator. The comparison uses
the exact time normalization, short parametrix, principal envelope
and fixed spatial collar, in that order. The two O(h) errors and the
O(h^(3/4)) error are absorbed in one scale-independent constant.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early

open Set MeasureTheory Filter LongChain
open scoped Topology Real ContDiff
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Helmholtz.Nontrapping.ShellGain.Causal
open Helmholtz.HourD (Operators)
open Helmholtz.HourD.Flight (ClassAt)
open Helmholtz.P1S4Regular (Cutoffs)
open Helmholtz.ShortSymbol (Symbol principal)
open Helmholtz.WFA3 (LocalShort)
open EscapeGraph (integralRep plane_tail)

variable {Y : Radial.Profile} {G : Set (Plane → ℝ)} {D : Operators} {U : ClassAt}
    {m n : ℝ → Plane → ℝ} {χ «ω» α : ℝ → ℝ} {l : Plane → ℝ}
    {a b S T A d k₀ c u J r R e τ : ℝ} {B L N : Symbol}

theorem leading (H : TimeGap.Band χ «ω» a b T)
    (M : MediumAt G U m d) (O : MediumAt G U n d)
    (hc : 0 < c) (hu : c ≤ u) (hJ : 1 ≤ J)
    (hmed : ∀ᶠ h in 𝓝[>] (0:ℝ), Arc.Media (m h) (n h) c u J)
    (hB : Fits S B) (hs : ∀ x ∈ footprint B, ‖x‖ ≤ 13/8)
    (hw : Cutoffs B B χ r R e) (loc : LocalShort m n χ B B τ)
    (hl : plateau l (7/4) 2) (ha : ContDiff ℝ 1 α) (hz : shortWeight «ω» α 0 = 1)
    (ht : ∀ t, shortWeight «ω» α t ≠ 0 → |t| ≤ 2*π*τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ Q : Op,
      integralRep Q (symbolKernel (principal (m h) (n h) B B χ) h) ∧
      ‖restrictedOp m n B B χ (shortWeight «ω» α) l h - Q‖ ≤ C*h^(3/4:ℝ) := by
  obtain ⟨K,hK,hk⟩ := Arc.principal_control hc hu hJ hw
  obtain ⟨W,hW,hg⟩ := plane_tail
  obtain ⟨C,hC,hf⟩ := approx_symbol M.motion.smooth O.motion.smooth hw hB.1 hB.1 loc hl
    (by norm_num : (13:ℝ)/8 < 7/4) hs (weights_short H ha) hz ht (mul_pos hK hW)
  refine ⟨C,hC,?_⟩
  filter_upwards [hmed,hf,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with s hm hf hh hs
  have hv := hk hm hh
  exact hf (Arc.commonEnvelope hh (le_of_lt hs) hK.le hg le_rfl)
    hv.kernel (fun x y => hv.2.1 x (x-y))

theorem chain_three {h E F C : ℝ} (hh : 0 < h) (hs : h ≤ 1) (he : 0 ≤ E)
    (hf : 0 ≤ F) {X Y Z Q : Op} (h₁ : ‖X-Y‖ ≤ E*h) (h₂ : ‖Z-Y‖ ≤ F*h)
    (h₃ : ‖Z-Q‖ ≤ C*h^(3/4:ℝ)) : ‖X-Q‖ ≤ (E+F+C)*h^(3/4:ℝ) := by
  rw [add_mul,add_mul]
  rw [norm_sub_rev] at h₂
  refine (norm_sub_le_norm_sub_add_norm_sub X Z Q).trans (add_le_add ?_ h₃)
  exact (norm_sub_le_norm_sub_add_norm_sub X Y Z).trans
    (add_le_add (h₁.trans (mul_le_mul_of_nonneg_left (small_power hh hs) he))
      (h₂.trans (mul_le_mul_of_nonneg_left (small_power hh hs) hf)))

theorem single (pair : BilinearPlancherel) (P : Physics Y G D S k₀ A d)
    (H : TimeGap.Band χ «ω» a b T)
    (M : MediumAt G U m d) (O : MediumAt G U n d)
    (X : Leg D m χ «ω» L S a b T) (Z : Leg D n χ «ω» N S a b T)
    (hc : 0 < c) (hu : c ≤ u) (hJ : 1 ≤ J)
    (hmed : ∀ᶠ h in 𝓝[>] (0:ℝ), Arc.Media (m h) (n h) c u J)
    (hB : Fits S B) (hs : ∀ x ∈ footprint B, ‖x‖ ≤ 13/8)
    (hw : Cutoffs B B χ r R e) (loc : LocalShort m n χ B B τ)
    (hdiag : ∀ C : ℝ, 0 ≤ C → DiagonalEstimate m n B B χ «ω» a b C)
    (hl : plateau l (7/4) 2) (ha : ContDiff ℝ 1 α) (hz : shortWeight «ω» α 0 = 1)
    (ht : ∀ t, shortWeight «ω» α t ≠ 0 → |t| ≤ 2*π*τ) :
    ∃ F C : ℝ, 0 < F ∧ 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ Q W R : Op,
      MeasuredPair S B B D (m h) (n h) χ a b h F Q W ∧
      integralRep R (symbolKernel (principal (m h) (n h) B B χ) h) ∧
      ‖(Q-Late.lateOp m n B B L N χ «ω» α l h)-R‖ ≤ C*h^(3/4:ℝ) := by
  have hl' := inner_plateau hl
  obtain ⟨F,E,hF,hE,hf⟩ := bridge pair P H M O X Z hB hB hdiag hl' ha
  obtain ⟨K,hK,hk⟩ := short_pair M.motion.smooth O.motion.smooth H.profile
    hB.1 hB.1 X.fits.1 Z.fits.1 hB.2 hB.2 hl' X.broad Z.broad
    (weights_short H ha) (short_support H α) 1
  obtain ⟨C,hC,hq⟩ := leading H M O hc hu hJ hmed hB hs hw loc hl ha hz ht
  refine ⟨F,E+K+C,hF,by positivity,?_⟩
  filter_upwards [hf,hk,hq,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with s hf hk hq hh ht
  obtain ⟨Q,W,hg,h₁⟩ := hf
  obtain ⟨R,hR,h₂⟩ := hq
  rw [pow_one] at hk
  exact ⟨Q,W,R,hg,hR,chain_three hh (le_of_lt ht) hE.le hK.le h₁ hk h₂⟩

end Helmholtz.Nontrapping.ShellGain.Early
end
