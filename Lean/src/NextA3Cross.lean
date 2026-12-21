import NextA3Gram
import HourPairedWindows

/-! Use identical angular representatives in the diagonal and
off-diagonal products. The diagonal inequalities select measurements
after the weights have been fixed by the two mixed spectral jumps. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late
open Set MeasureTheory Filter
open scoped Real Topology ContDiff
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Helmholtz.Nontrapping.EscapeGraph (integralRep)
open Helmholtz.HourD (Operators positive_rows)
open Helmholtz.HourD.Flight (ClassAt)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.Paper.SmoothRows (gram)
open Helmholtz.P1S4Actual (Pure physical_bound)
open Causal (observedPair widen_loss MediumAt)

variable {Y : Radial.Profile} {G : Set (Plane → ℝ)} {D : Operators} {U : ClassAt}
    {m n : ℝ → Plane → ℝ} {χ «ω» α : ℝ → ℝ} {a b S T A d k₀ h : ℝ} {B J E F : Symbol}

theorem measurements (P : Physics Y G D S k₀ A d) (H : TimeGap.Band χ «ω» a b T)
    (M : MediumAt G U m d) (N : MediumAt G U n d)
    (X : Exit m χ «ω» S T) (Z : Exit n χ «ω» S T)
    (hb : Causal.Fits S B) (hj : Causal.Fits S J)
    (hdiag : ∀ C : ℝ, 0 ≤ C → DiagonalEstimate m n B J χ «ω» a b C) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (w : Weights (m h)) (z : Weights (n h)),
      let R := observedPair D S h B J w z
      Continuous (bandProfile χ R) ∧
      (∀ x ∉ footprint B, ∀ E, R.1 E x = 0) ∧
      ∃ Q : Signal →L[ℂ] BandData a b, measuresRows χ R Q ∧ ‖Q‖ ≤ 4*π*h*L := by
  obtain ⟨C,hC,hc⟩ := physical_window P H X M.motion.smooth M.admitted hb.1 hb.1 hb.2 hb.2 0
  obtain ⟨K,hK,hk⟩ := physical_window P H Z N.motion.smooth N.admitted hj.1 hj.1 hj.2 hj.2 0
  obtain ⟨L,hL,ht⟩ := hdiag _ (add_nonneg hC hK)
  refine ⟨L,hL,?_⟩
  filter_upwards [ht,M.admitted,N.admitted,hc,hk,self_mem_nhdsWithin]
    with h hs hm hn hc' hk' hh w z
  have hp : 0 < h := hh
  have hu := positive_rows P.classical P.lower P.radius P.cuts hm.2 hm.1
  have hv := positive_rows P.classical P.lower P.radius P.cuts hn.2 hn.1
  let R := observedPair D S h B J w z
  have hf : Continuous (bandProfile χ R) :=
    observed_profile H.profile (observed_positive P.cuts hm.2 w hb.1 hp hm.1.1.continuous hu)
      (observed_positive P.cuts hn.2 z hj.1 hp hn.1.1.continuous hv)
  have hzero : ∀ x ∉ footprint B, ∀ E, R.1 E x = 0 :=
    fun _ hx => trace_zero hb.1 hp w _ hx
  have hW := widen_loss (hc'.2 w) (le_add_of_nonneg_right hK) hp
  have hV := widen_loss (hk'.2 z) (le_add_of_nonneg_left hC) hp
  obtain ⟨Q,hQ,_,hq⟩ := hs R hf hzero (by simpa using! hW) (by simpa using! hV)
  exact ⟨hf,hzero,Q,hQ,hq⟩

theorem cross_support {S : Set Plane} {R W : FieldPair} (a b h : ℝ) (χ : ℝ → ℝ)
    (hr : ∀ x ∉ S, ∀ E, R.1 E x = 0) (hw : ∀ x ∉ S, ∀ E, W.1 E x = 0) :
    supportedPair S (productKernel a b h χ R W) := by
  intro x y hxy
  rcases hxy with hx|hy
  · simp [productKernel,densityPair,gram,hr x hx]
  simp [productKernel,densityPair,gram,hw y hy]

theorem mixed_compare {S : Set Plane} {R U : FieldPair} {W V : Kernel}
    {K L : LongChain.Op} {C : ℝ}
    (hh : 0 < h) (hs : IsCompact S) (hc : 0 ≤ C)
    (hr : Continuous (bandProfile χ R)) (hu : Continuous (bandProfile χ U))
    (h₁ : ∀ x ∉ S, ∀ E, R.1 E x = 0) (h₂ : ∀ x ∉ S, ∀ E, U.1 E x = 0)
    (hω : Continuous «ω») (hw : joint W) (hv : joint V)
    (hW : ∀ t, supportedPair S (W t))
    (hk : kernelAction K (productKernel a b h χ R U))
    (hl : kernelAction L (piece h T (wholeWeight «ω») W V))
    (he : ∀ x y, ‖productKernel a b h χ R U x y -
      piece h T (wholeWeight «ω») W V x y‖ ≤ C) :
    ‖L‖ ≤ ‖K‖ + (C+1)*(area S+1) := by
  have hm := (product_continuous hh hr hu a b).measurable
  have hn := piece_measurable h T (show Continuous (wholeWeight «ω») from hω.pow 2) hw hv
  have hsup : supportedPair S (fun x y => productKernel a b h χ R U x y -
      piece h T (wholeWeight «ω») W V x y) := by
    intro x y hxy
    exact sub_eq_zero.mpr ((cross_support a b h χ h₁ h₂ x y hxy).trans
      (piece_support h T (wholeWeight «ω») V hW x y hxy).symm)
  have hd := compact_schur hs (subtract_kernel hk hl) (hm.sub hn) hsup
    (show 0 < C+1 by positivity)
    (fun x y => (he x y).trans (le_add_of_nonneg_right zero_le_one))
  calc
    ‖L‖ = ‖K - (K - L)‖ := by rw [sub_sub_cancel]
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add le_rfl hd)

theorem whole_action (M : MediumAt G U m d) (N : MediumAt G U n d)
    (H : TimeGap.Band χ «ω» a b T) (hb : Pure B) (hj : Pure J) (he : Pure E) (hf : Pure F) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), kernelAction (partOp m n B J E F χ (wholeWeight «ω») h)
      (partK m n B J E F χ (wholeWeight «ω») T h) := by
  have hω : ContDiff ℝ 1 (wholeWeight «ω») := (H.smooth.of_le (by simp)).pow 2
  refine short_action M.motion.smooth N.motion.smooth H.profile hb hj he hf hω ?_
  intro t ht
  by_contra! h
  exact ht (by simp [wholeWeight,H.stop t h.le])

set_option maxHeartbeats 1000000 in
theorem cross_bound (pair : BilinearPlancherel)
    (P : Physics Y G D S k₀ A d) (H : TimeGap.Band χ «ω» a b T)
    (M : MediumAt G U m d) (N : MediumAt G U n d)
    (X : Exit m χ «ω» S T) (Z : Exit n χ «ω» S T)
    (hb : Causal.Fits S B) (hj : Causal.Fits S J)
    (he : Causal.Fits S E) (hf : Causal.Fits S F)
    (hout : ∀ C : ℝ, 0 ≤ C → DiagonalEstimate m n B J χ «ω» a b C)
    (hin : ∀ C : ℝ, 0 ≤ C → DiagonalEstimate m n E F χ «ω» a b C) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      ‖partOp m n B J E F χ (wholeWeight «ω») h‖ ≤ C := by
  obtain ⟨L,hL,hl⟩ := measurements P H M N X Z hb hj hout
  obtain ⟨R,hR,hr⟩ := measurements P H M N X Z he hf hin
  obtain ⟨C,hC,hc⟩ := physical_window P H X M.motion.smooth M.admitted hb.1 he.1 hb.2 he.2 0
  obtain ⟨D₀,hD,hd⟩ := physical_window P H Z N.motion.smooth N.admitted hj.1 hf.1 hj.2 hf.2 0
  obtain ⟨B₀,hB,hb₀⟩ := physical_bound (m:=m) hb.1 he.1 H.profile
  obtain ⟨F₀,hF,hf₀⟩ := physical_bound (m:=n) hj.1 hf.1 H.profile
  have clock : TimeGap.Clock «ω» T := ⟨H.smooth,H.compact,H.unit,H.even,H.length,H.stop⟩
  obtain ⟨J₀,hJ,hcap⟩ := clock_bound clock
  let K := twoLoss a b (C+D₀) (timeCap T J₀ (B₀+F₀))
  have hK : 0 ≤ K := two_loss_nn _ _ (add_nonneg hC hD)
    (time_cap_nn _ hJ (add_nonneg hB.le hF.le))
  let Ω := footprint B ∪ footprint E
  have hΩ : IsCompact Ω := (footprint_compact hb.1).union (footprint_compact he.1)
  have harea : 0 ≤ area Ω := ENNReal.toReal_nonneg
  refine ⟨L*R+(K+1)*(area Ω+1),by positivity,?_⟩
  filter_upwards [hl,hr,hc,hd,whole_action M N H hb.1 hj.1 he.1 hf.1,
    mixed_joint M.motion.smooth hb.1 he.1 H.profile,
    mixed_joint N.motion.smooth hj.1 hf.1 H.profile,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)]
    with h h₁ h₂ h₃ h₄ h₅ hw hv hh hh'
  have hpos : 0 < h := hh
  obtain ⟨⟨w⟩,hw'⟩ := h₃
  obtain ⟨⟨z⟩,hz'⟩ := h₄
  obtain ⟨ho,hzo,A₁,ha₁,hb₁⟩ := h₁ w z
  obtain ⟨hi,hzi,A₂,ha₂,hb₂⟩ := h₂ w z
  have hg := gram_acts hpos ha₁ ha₂
  have hnorm := (cross_norm hpos hL.le hR.le ha₁ ha₂ hg hb₁ hb₂
    (le_refl ‖(0:LongChain.Op)‖)).1
  have hW : ∀ t ∈ Icc (-T) T, ∀ x y,
      ‖fieldKernel m B E χ h t x y‖ ≤ (B₀+F₀)*(h⁻¹)^2 := by
    intro t _ x y
    rw [inv_pow]
    exact (hb₀ h hpos t (x,y)).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hF.le) (by positivity))
  have hV : ∀ t ∈ Icc (-T) T, ∀ x y,
      ‖fieldKernel n J F χ h t x y‖ ≤ (B₀+F₀)*(h⁻¹)^2 := by
    intro t _ x y
    rw [inv_pow]
    exact (hf₀ h hpos t (x,y)).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hB.le) (by positivity))
  have hM := mixed_support hb.1 he.1 hpos (show footprint B ⊆ Ω from subset_union_left)
    (show footprint E ⊆ Ω from subset_union_right) m χ
  refine (mixed_compare (C:=K) hpos hΩ hK ho hi
    (fun x hx => hzo x (fun h => hx (Or.inl h))) (fun y hy => hzi y (fun h => hy (Or.inr h)))
    H.smooth.continuous hw hv hM hg h₅ ?_).trans (add_le_add hnorm le_rfl)
  intro x y
  have htime := two_times pair hpos (le_of_lt hh') (le_refl (0:ℝ)) (add_nonneg hC hD)
    (add_nonneg hB.le hF.le) hJ ho hi hw hv H.smooth.continuous (clock_support clock)
    H.even hcap hW hV
    (by simpa using! widen_loss (hw' w) (le_add_of_nonneg_right hD) hpos)
    (by simpa using! widen_loss (hz' z) (le_add_of_nonneg_left hC) hpos) x y
  simpa only [Real.rpow_zero,mul_one] using htime

end Helmholtz.Nontrapping.ShellGain.Late
end
