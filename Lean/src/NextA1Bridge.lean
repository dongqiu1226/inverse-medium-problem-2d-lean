import NextA1Leg

/-!
Combine the physical measurement and both time windows. The M, N
which realize the two traces belong to the chosen Gram branch, and
its multiplier W is recorded for later identification across patches.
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
open Helmholtz.P1S4Actual (Pure)
open Helmholtz.ShortSymbol (Symbol)

variable {Y : Radial.Profile} {G : Set (Plane → ℝ)} {D : Operators} {U : ClassAt}
    {m n : ℝ → Plane → ℝ} {χ «ω» α : ℝ → ℝ} {l : Plane → ℝ}
    {a b S T A d k₀ C : ℝ} {B J L N : Symbol}

def MeasuredPair (S : ℝ) (B J : Symbol) (D : Operators) (m n : Plane → ℝ) (χ : ℝ → ℝ)
    (a b h C : ℝ) (Q W : Op) :=
  ActsBy W (fun x => ((Real.sqrt (m x*n x):ℝ):ℂ)⁻¹) ∧
  ∃ g : GramBranch Q W a b h, g.s = D.r m ∧ g.t = D.r n ∧ g.χ = χ ∧ ‖g.M‖ ≤ 4*π*h*C ∧
    ∃ (w : Weights m) (z : Weights n), measuresRows χ (observedPair D S h B J w z) g.M

theorem weights_short (H : TimeGap.Band χ «ω» a b T) (ha : ContDiff ℝ 1 α) :
    ContDiff ℝ 1 (shortWeight «ω» α) := ha.mul ((H.smooth.of_le (by simp)).pow 2)

theorem weights_long (H : TimeGap.Band χ «ω» a b T) (ha : ContDiff ℝ 1 α) :
    ContDiff ℝ 1 (longWeight «ω» α) :=
  (contDiff_const.sub ha).mul ((H.smooth.of_le (by simp)).pow 2)

theorem long_support (H : TimeGap.Band χ «ω» a b T) (α : ℝ → ℝ) (t : ℝ)
    (ht : longWeight «ω» α t ≠ 0) : |t| ≤ T := by
  by_contra hn
  exact ht (by simp [longWeight,H.stop t (le_of_not_ge hn)])

theorem bridge (pair : BilinearPlancherel) (P : Physics Y G D S k₀ A d)
    (H : TimeGap.Band χ «ω» a b T)
    (M : MediumAt G U m d) (O : MediumAt G U n d)
    (X : Leg D m χ «ω» L S a b T) (Z : Leg D n χ «ω» N S a b T)
    (hB : Fits S B) (hJ : Fits S J)
    (hdiag : ∀ C : ℝ, 0 ≤ C → DiagonalEstimate m n B J χ «ω» a b C)
    (hl : plateau l (3/2) 2) (hα : ContDiff ℝ 1 α) :
    ∃ F E : ℝ, 0 < F ∧ 0 < E ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∃ Q W : Op, MeasuredPair S B J D (m h) (n h) χ a b h F Q W ∧
        ‖(Q - Late.lateOp m n B J L N χ «ω» α l h) -
          pairedOp m n B J L N χ (shortWeight «ω» α) l h‖ ≤ E*h := by
  obtain ⟨x⟩ := X.exit
  obtain ⟨z⟩ := Z.exit
  have hm := M.motion.smooth
  have hn := O.motion.smooth
  obtain ⟨F,hF,hf⟩ := actual_gram P H x z hm hn M.admitted O.admitted hB.1 hJ.1
    hB.2 hJ.2 hdiag hl
  obtain ⟨I,hI,hi⟩ := X.window P H M hB hl
  obtain ⟨I',hI',hi'⟩ := Z.window P H O hJ hl
  have he := Late.trim_pure hl.1 X.fits.1
  have hg := Late.trim_pure hl.1 Z.fits.1
  obtain ⟨C,hC,hc⟩ := field_cap m H hB.1 he
  obtain ⟨C',hC',hc'⟩ := field_cap n H hJ.1 hg
  obtain ⟨q,hq⟩ := H.smooth.continuous.norm.exists_forall_ge_of_hasCompactSupport H.compact.norm
  have hd (t : ℝ) (_ : t ∈ Icc (-T) T) : |«ω» t| ≤ ‖«ω» q‖ := hq t
  let K := (footprint B ∪ footprint (trim l L)) ∪ Metric.closedBall (0:Plane) 2
  have hk : IsCompact K :=
    ((footprint_compact hB.1).union (footprint_compact he)).union (isCompact_closedBall _ _)
  have hKB : footprint B ⊆ K := fun _ h => Or.inl (Or.inl h)
  have hKL : footprint (trim l L) ⊆ K := fun _ h => Or.inl (Or.inr h)
  have hK (y : Plane) (hy : y ∉ K) : l y = 0 := by
    apply hl.2.2.2.2
    by_contra hn'
    exact hy (Or.inr (by rw [Metric.mem_closedBall,dist_zero_right];exact (not_le.mp hn').le))
  have hI₀ := add_nonneg hI hI'
  have hC₀ := add_nonneg hC.le hC'.le
  refine ⟨F,_,hF,split_positive a b T hI₀ hC₀ (norm_nonneg («ω» q)) K,?_⟩
  filter_upwards [hf,hi,hi',Leg.continuous P H M O hB.1 hJ.1,
    Late.mixed_joint hm hB.1 he H.profile,Late.mixed_joint hn hJ.1 hg H.profile,
    short_action hm hn H.profile hB.1 hJ.1 he hg (weights_short H hα) (short_support H α),
    short_action hm hn H.profile hB.1 hJ.1 he hg (weights_long H hα) (long_support H α),
    self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)]
    with s hf hi hi' hcont hw hv hs ht h₀ h₁
  have hh : 0 < s := h₀
  obtain ⟨w,v,W,Q,g,_,hu,hu',hχ,hLambda,hm',hn',hκ,hobs,hM,hQ⟩ := hf
  have hW := g.hw
  rw [hm',hn'] at hW
  have hU := g.hc
  rw [hm',hn',hu,hu',hχ,hLambda,hκ] at hU
  refine ⟨Q,W,⟨hW,g,hu,hu',hχ,hM,w,v,hobs⟩,?_⟩
  refine split_bound pair hh (le_of_lt h₁) hI₀ hC₀ (norm_nonneg («ω» q)) (hcont w v) hU
    hw hv H.smooth.continuous hα.continuous (stopped H) H.even hd ?_ ?_
    (widen_loss (hi w) (le_add_of_nonneg_right hI') hh)
    (widen_loss (hi' v) (le_add_of_nonneg_left hI) hh) hk ?_ ?_
    (Late.mixed_support hB.1 he hh hKB hKL m χ) hQ ht hs
  · intro t _ p y
    exact (hc s hh t p y).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hC'.le) (sq_nonneg _))
  · intro t _ p y
    exact (hc' s hh t p y).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hC.le) (sq_nonneg _))
  · intro p hp E
    exact trace_zero hB.1 hh w _ (fun h => hp (hKB h)) E
  intro y hy E
  simp only [inputRows,maskPair,plane_mask_row,hK y hy,zero_mul,zero_smul]

end Helmholtz.Nontrapping.ShellGain.Early
end
