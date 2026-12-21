import FinishDLongTransfer

/-! For any angular representatives use their exact product, not a
time integral, for the full Gram operator. The pointwise Stone error
includes the off-band tail and is uniform on the entire plane. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late
open Set MeasureTheory Filter Causal LongChain
open scoped Topology Real ContDiff
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Helmholtz.HourD (Operators positive_rows)
open Helmholtz.HourD.Flight (ClassAt)
open Helmholtz.P1S4Actual (Pure)
open Helmholtz.ShortSymbol (Symbol)

variable {Y : Radial.Profile} {G : Set (Plane → ℝ)} {D : Operators} {U : ClassAt}
    {m n : ℝ → Plane → ℝ} {χ «ω» α : ℝ → ℝ} {l : Plane → ℝ}
    {a b S T A d k₀ C : ℝ} {B L R : Symbol}

def spectralRows (D : Operators) (l u v : Plane → ℝ) (h : ℝ) :=
  inputRows h (fun _ _ => 1) l u v (D.r u) (D.r v)

def spectralKernel (D : Operators) (S a b h : ℝ) (χ : ℝ → ℝ)
    (l : Plane → ℝ) (B : Symbol) {u v : Plane → ℝ} (w : Weights u) (z : Weights v) :=
  productKernel a b h χ (observedPair D S h B B w z) (spectralRows D l u v h)

structure ProductAt (D : Operators) (S a b h : ℝ) (χ : ℝ → ℝ)
    (l : Plane → ℝ) (B : Symbol) {u v : Plane → ℝ} (w : Weights u) (z : Weights v)
    (Q : Op) : Prop where
  gram : ∃ M N : Signal →L[ℂ] BandData a b,
    measuresRows χ (observedPair D S h B B w z) M ∧
    measuresRows χ (spectralRows D l u v h) N ∧ Q = gramOperator h M N
  acts : kernelAction Q (spectralKernel D S a b h χ l B w z)
  continuous : Continuous (Function.uncurry (spectralKernel D S a b h χ l B w z))
  support : supportedPair diskTwo (spectralKernel D S a b h χ l B w z)

theorem mask_zero (hl : plateau l (21/16) (23/16)) (x : Plane) (hx : 2 ≤ ‖x‖) :
    l x = 0 := hl.2.2.2.2 x (by linarith)

theorem spectral_product {u v : Plane → ℝ} {h : ℝ} (w : Weights u) (z : Weights v)
    (hh : 0 < h) (hb : Pure B) (hs : Inside 2 B) (hl : plateau l (21/16) (23/16))
    (hR : Continuous (bandProfile χ (observedPair D S h B B w z)))
    (hI : Continuous (bandProfile χ (spectralRows D l u v h))) (a b : ℝ) :
    ∃ Q, ProductAt D S a b h χ l B w z Q := by
  have hk : IsCompact diskTwo := isCompact_closedBall _ _
  have hx : ∀ x ∉ diskTwo, ∀ E, (observedPair D S h B B w z).1 E x = 0 :=
    fun _ ho => trace_zero hb hh w _ (fun he => ho (hs.subset he))
  have hy : ∀ y ∉ diskTwo, ∀ E, (spectralRows D l u v h).1 E y = 0 := by
    intro y ho E
    have ht : 2 < ‖y‖ := by simpa [diskTwo,Metric.mem_closedBall] using ho
    simp only [spectralRows,inputRows,maskPair,plane_mask_row,mask_zero hl y ht.le,
      zero_mul,zero_smul]
  obtain ⟨M,hM⟩ := create_measurement a b hR hk (fun x ho E => Or.inl (hx x ho E))
  obtain ⟨N,hN⟩ := create_measurement a b hI hk (fun x ho E => Or.inl (hy x ho E))
  exact ⟨gramOperator h M N,⟨M,N,hM,hN,rfl⟩,gram_acts hh hM hN,
    product_continuous hh hR hI a b,cross_support a b h χ hx hy⟩

theorem absorb_order {h : ℝ} (hh : 0 < h) (hc : C*h ≤ 1) (k : ℕ) :
    C*h^(k+1) ≤ h^k := by
  rw [pow_succ',← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) hc

theorem small_cost (C : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), C*h ≤ 1 :=
  ((show Continuous (fun h : ℝ => C*h) by fun_prop).continuousWithinAt.eventually
    (gt_mem_nhds (show C*(0:ℝ) < 1 by simp))).mono fun _ hh => le_of_lt hh

set_option maxHeartbeats 2000000 in
theorem exact_product_path (P : Physics Y G D S k₀ A d) (H : TimeGap.Band χ «ω» a b T)
    (M : MediumAt G U m d) (O : MediumAt G U n d)
    (X : SpectralLeg D m χ «ω» l L S a b T) (Z : SpectralLeg D n χ «ω» l R S a b T)
    (hB : Causal.Fits S B) (hs : Inside 2 B) (hl : plateau l (21/16) (23/16)) (k : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (w : Weights (m h)) (z : Weights (n h)),
      (∃ Q, ProductAt D S a b h χ l B w z Q) ∧ ∀ x y,
      ‖spectralKernel D S a b h χ l B w z x y -
        partK m n B B (trim l L) (trim l R) χ (wholeWeight «ω») T h x y‖ ≤ h^k := by
  obtain ⟨I,hI,hi⟩ := X.windows B hB (k+1)
  obtain ⟨J,hJ,hj⟩ := Z.windows B hB (k+1)
  have he := trim_pure hl.1 X.fits.1
  have hg := trim_pure hl.1 Z.fits.1
  obtain ⟨C,hC,hc⟩ := Early.field_cap m H hB.1 he
  obtain ⟨F,hF,hf⟩ := Early.field_cap n H hB.1 hg
  obtain ⟨q,hq⟩ := H.smooth.continuous.norm.exists_forall_ge_of_hasCompactSupport H.compact.norm
  have hd (t : ℝ) (_ : t ∈ Icc (-T) T) : |«ω» t| ≤ ‖«ω» q‖ := hq t
  let V := twoLoss a b (I+J) (timeCap T ‖«ω» q‖ (C+F))
  filter_upwards [hi,hj,Early.Leg.continuous P H M O hB.1 hB.1,
    mixed_joint M.motion.smooth hB.1 he H.profile,
    mixed_joint O.motion.smooth hB.1 hg H.profile,
    M.admitted,O.admitted,small_schur,small_cost V]
    with h hi' hj' hcont hw hv hm hn hscale hsmall w z
  have hh := hscale.1
  have hu := positive_rows P.classical P.lower P.radius P.cuts hm.2 hm.1
  have hv' := positive_rows P.classical P.lower P.radius P.cuts hn.2 hn.1
  have hU : Continuous (bandProfile χ (spectralRows D l (m h) (n h) h)) :=
    (input_profile hh hm.1.1.continuous hn.1.1.continuous hl.1.continuous
      (plateau_compact hl) hu hv' H.profile (fun _ _ => 1)).1
  refine ⟨spectral_product w z hh hB.1 hs hl (hcont w z) hU a b,?_⟩
  intro x y
  have hW (t : ℝ) (_ : t ∈ Icc (-T) T) (p q : Plane) :
      ‖fieldKernel m B (trim l L) χ h t p q‖ ≤ (C+F)*(h⁻¹)^2 :=
    (hc h hh t p q).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hF.le) (sq_nonneg _))
  have hV (t : ℝ) (_ : t ∈ Icc (-T) T) (p q : Plane) :
      ‖fieldKernel n B (trim l R) χ h t p q‖ ≤ (C+F)*(h⁻¹)^2 :=
    (hf h hh t p q).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hC.le) (sq_nonneg _))
  refine (two_times Early.bilinear hh hscale.2.1 (by positivity : 0 ≤ ((k+1:ℕ):ℝ))
    (add_nonneg hI hJ) (add_nonneg hC.le hF.le) (norm_nonneg («ω» q)) (hcont w z) hU
    hw hv H.smooth.continuous (Early.stopped H) H.even hd hW hV
    (widen_loss (hi'.2 w) (le_add_of_nonneg_right hJ) hh)
    (widen_loss (hj'.2 z) (le_add_of_nonneg_left hI) hh) x y).trans ?_
  rw [Real.rpow_natCast]
  exact absorb_order hh hsmall k

end Helmholtz.Nontrapping.ShellGain.Late
end
