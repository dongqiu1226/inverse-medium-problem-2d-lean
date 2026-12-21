import NextA2GreenClock
import NextA2GreenLocal
import HourTerminalWindow

/-! Middle source kernel of the C¹,¹ branch. A single pair of equal
cutoffs works simultaneously for all h, both coordinates, and the
whole closed interval of energies. The bound is independent of the
test signal. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Set Filter MeasureTheory
open scoped Real Topology InnerProduct ComplexConjugate ContDiff
open Helmholtz.WaveWindow.FirstWave.CommonDisk (volumeFactor)
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.P1S4Actual (Pure physical_bound)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.HourD (Operators)

variable {Y : Radial.Profile} {G : Set (Plane → ℝ)} {D : Operators}
    {m q : ℝ → Plane → ℝ} {ϑ «ω» : ℝ → ℝ} {a b S T δ A d k₀ : ℝ}

theorem source_window (ref : StaticConstruction.ClassicalRules)
    (P : Physics Y G D S k₀ A d) (hS : 5 ≤ S)
    (ha : 0 < a) (hab : a ≤ b) (H : Profile ϑ)
    (hδ : 0 < δ) (hone : ∀ E ∈ Icc (a^2) (b^2), ∀ s, |s-E| < δ → ϑ s = 1)
    (hω : Clock «ω» T) (X : Exit m ϑ «ω» S T) (M : Motion m)
    (hg : ∀ᶠ h in 𝓝[>] (0:ℝ), Eligible d (m h) ∧ m h ∈ G)
    (hq : ∀ᶠ h in 𝓝[>] (0:ℝ), Continuous (q h)) :
    ∃ (B : Symbol) (C₀ : ℝ), Pure B ∧ 0 ≤ C₀ ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ C ≥ C₀,
      ∃ W : Kernel, GreenWindow (D.R (m h)) (m h) (q h) W a b h C ∧ joint W ∧
        ∀ E x y, ‖x‖ ≤ 2 → ‖y‖ ≤ 2 → W E x y = upperTime h «ω» (fieldKernel m B B ϑ h) E x y := by
  have hs : 4 ≤ S := by linarith
  obtain ⟨B,hB,hl⟩ := localized_symbol ref M H hs hω.length
  obtain ⟨J,hJ,hj⟩ := wave_error H hB hs hl
  obtain ⟨L,_,hle⟩ := physical_bound (m:=m) hB hB H
  obtain ⟨F,hf⟩ := P.asymptotic
  obtain ⟨R,K,hR,hK,hw⟩ := weight_uniform M.smooth
  obtain ⟨Z,hZ,hz⟩ := actual_return P.classical P.divergence hf X.cone P.radius X.outside
    X.high ha b hω.length (hω.smooth.of_le (by simp)) X.late X.pure X.action X.decay
    H P.lower hK 0
  obtain ⟨s,hs'⟩ := H.smooth.continuous.norm.exists_forall_ge_of_hasCompactSupport H.compact.norm
  obtain ⟨u,hu⟩ := hω.smooth.continuous.norm.exists_forall_ge_of_hasCompactSupport hω.compact.norm
  obtain ⟨Λ,hΛ⟩ := H.compact.isCompact.exists_bound_of_continuousOn
    (continuous_id : Continuous (fun s : ℝ => s)).continuousOn
  have hΛ' (x : ℝ) (hx : |Λ| < |x|) : ϑ x = 0 := by
    by_contra hn
    have hh : ‖x‖ ≤ Λ := hΛ _ (subset_tsupport ϑ hn)
    exact (not_le.mpr hx) ((Real.norm_eq_abs _).symm.le.trans (hh.trans (le_abs_self _)))
  let O := (Real.sqrt d)⁻¹
  let C₀ := windowCost A R b Z S O ‖ϑ s‖ δ + b^2*(‖«ω» u‖*J*T*O^2)
  have hA := P.bounded.nonneg
  have hT := hω.length
  have hb := ha.le.trans hab
  have hO : 0 ≤ O := by unfold O; positivity
  refine ⟨B,C₀,hB,add_nonneg (windowCost_nn hA hR hb hZ hO (norm_nonneg _) hδ S)
    (by positivity),?_⟩
  have hk : ∀ᶠ h in 𝓝[>] (0:ℝ), k₀ ≤ a/h := by
    have he : 0 < a/(|k₀|+1) := by positivity
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds he)] with h hh hu
    have hp : 0 < h := hh
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (show k₀ ≤ |k₀|+1 by linarith [le_abs_self k₀]) hp.le).trans
      ((lt_div_iff₀ (by positivity : 0 < |k₀|+1)).mp hu).le
  filter_upwards [hj,hg,hq,hw,hz,hk,field_joint M hB H,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with
      h hj hg hq hw hz hk hfield hh hu' C hC
  have hp : 0 < h := hh
  have hu₁ : h ≤ 1 := le_of_lt hu'
  obtain ⟨w⟩ := hw.2.1
  have hn (x : Plane) := P.lower.trans_le (hg.1.2.1 x)
  obtain ⟨Ω,meas,hΦ⟩ := realise P.spectral w hn h
  letI := meas
  obtain ⟨μ,Φ,p,_,onto,hp',hp₀,rep⟩ := hΦ
  obtain ⟨U,Q,ev,hQ,he⟩ := spectral_window_exists w hn onto hp' hp₀ rep
    H.smooth.continuous H.compact H.positive
  obtain ⟨_,_,_,_,_,hy⟩ := spectral_cutoffs onto hp' |Λ| (abs_nonneg _)
  have hcont (f) : Continuous (fun t => U t (Q f)) :=
    window_strong ev hy (abs_nonneg _) hQ (fun ξ ht => by rw [hΛ' _ ht,Complex.ofReal_zero]) f
  obtain ⟨V,N,hV,hN,hv,hclose⟩ := normalized_wave H hB hp hcont he hj
  have hret := hz hg.1 w (hw.2.2 w) onto hp' rep ev hQ
  refine localized_physical P.classical P.lap P.cuts P.bounded P.lower hg.1 hg.2 hw.1
    ha hab hp hu₁ hk (by linarith) hq w (inverse_ellipticity P.lower hg.1 w) onto hp' rep
    ev hQ H.smooth.continuous.measurable (norm_nonneg (ϑ s))
    (fun x => (Real.norm_eq_abs _).symm.le.trans (hs' x)) (abs_nonneg Λ) hΛ' hδ hone
    (hω.smooth.of_le (by simp)) hω.unit hω.length hω.stop hfield hv
    (L:=L*(h^2)⁻¹) (fun t x y => hle h hp t (x,y)) hV hN hclose
    (W:=‖«ω» u‖) (fun t => (Real.norm_eq_abs _).symm.le.trans (hu t)) hJ
    (by positivity) hret (le_trans ?_ hC)
  have hvS : 0 ≤ volumeFactor S := norm_nonneg _
  have hZ' : Z*h^((0:ℕ)+3) ≤ Z := mul_le_of_le_one_right hZ (pow_le_one₀ hp.le hu₁)
  unfold C₀ O windowCost transferCost
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ' (by positivity)) hvS)
    le_rfl) le_rfl

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
end
