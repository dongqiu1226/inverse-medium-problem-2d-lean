import HourGramFields
import ScUniformGram

/- Uniform diagonal gain at a compact set of positive momenta.
The two masks can be chosen after fixing d. The constant may depend
on the masks and the density remainders, but not on h or the rows. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open MeasureTheory Filter Set
open scoped Real Topology ContDiff
open Helmholtz.P1S4Actual Helmholtz.P1S4Profile Helmholtz.P1S4Moving
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.P1S4Reference (Approaches)
open Helmholtz.Concentration hiding Plane
open Helmholtz.Concentration.Virial Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows

variable {m n : ℝ → Plane → ℝ} {w f : Fn} {χ «ω» : ℝ → ℝ}
    {T ρ c C₀ : ℝ} {Z : Set Phase}

def DiagonalEstimate (m n : ℝ → Plane → ℝ) (B D : Symbol) (χ «ω» : ℝ → ℝ) (a b A : ℝ) :=
  ∃ L : ℝ, 0 < L ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
    ∀ R : FieldPair, Continuous (bandProfile χ R) →
    (∀ x ∉ footprint B, ∀ E, R.1 E x = 0) →
    windowLoss a b h 0 A χ «ω» R.1 R.1 (fieldKernel m B B χ h) →
    windowLoss a b h 0 A χ «ω» R.2 R.2 (fieldKernel n D D χ h) →
    ∃ M : Signal →L[ℂ] BandData a b, measuresRows χ R M ∧
      kernelAction (gramOperator h M M) (productKernel a b h χ R R) ∧
      ‖M‖ ≤ (4*π*h)*L

theorem physical_diagonal (calculusRules : Calculus) (pair : BilinearPlancherel)
    (M : Motion m) (N : Motion n) (H : Profile χ)
    (hf : CompleteFlow w) (ha : ContDiff ℝ 1 w) (hl : Approaches m w)
    (hb : Bounds w C₀) (hflat : flatOutside w ρ) (hk : IsCompact Z)
    (hx : ∀ z ∈ Z, ‖z.1‖ ≤ ρ) (he : ∀ z ∈ Z, z.2 ≠ 0)
    (hp : ∀ z ∈ Z, 0 < sampledEnergy w z)
    (hc : 0 < c) (hv : ∀ x : Plane, ‖x‖ ≤ ρ → Positive w f c x)
    (hT : 0 ≤ T) (hω : ContDiff ℝ 1 «ω») (h₀ : «ω» 0 = 1)
    (hs : ∀ t ∉ Icc (-T) T, «ω» t = 0) (hev : ∀ t, «ω» (-t) = «ω» t) :
    ∃ d : ℝ, 0 < d ∧ ∀ z ∈ Z, ∀ B D : Symbol, Helmholtz.P1S4Actual.Pure B → Helmholtz.P1S4Actual.Pure D →
      near B z d → near D z d → ∀ a b A : ℝ, 0 ≤ A → DiagonalEstimate m n B D χ «ω» a b A := by
  obtain ⟨τ,hτ,hshort⟩ := WFA3.common_window calculusRules M.smooth N.smooth M.unique N.unique
    M.solves N.solves H hk he
  obtain ⟨α,hα,hleft,ha',hzero,hcut,ht⟩ := split_weight hτ hω h₀ hs
  obtain ⟨r,hr,hdiag⟩ := lemma_4_6_relative pair hf ha hb hflat hk hx hp hc hv
    (mul_pos Real.pi_pos hτ) T
  have hm : ∃ s : ℝ, 0 < s ∧ ∀ z ∈ Z, s ≤ ‖z.2‖ := by
    rcases Z.eq_empty_or_nonempty with he'|hne
    · exact ⟨1,zero_lt_one,by simp [he']⟩
    obtain ⟨z,hz,hmin⟩ := hk.exists_isMinOn hne (continuous_snd.norm.continuousOn)
    exact ⟨_,norm_pos_iff.mpr (he z hz),fun x hx => hmin hx⟩
  obtain ⟨s,hs',hmin⟩ := hm
  let d := min τ (min (r/3) (s/4))
  have hd : 0 < d := by unfold d; positivity
  have hdr : 3*d ≤ r := by
    have h : d ≤ r/3 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hds : 4*d ≤ s := by
    have h : d ≤ s/4 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  refine ⟨d,hd,?_⟩
  intro z hz B D hB hD hb' hd' a b A hA
  have loc := hshort z hz B D hB hD
    (fun _ hy => (hb' _ hy).trans (min_le_left _ _))
    (fun _ hy => (hd' _ hy).trans (min_le_left _ _))
  obtain ⟨K,hK,hk'⟩ := local_short_operator M.smooth N.smooth H hB hD hB hD
    loc ha' hzero hcut ht
  obtain ⟨C,hC,hfields⟩ := gram_fields calculusRules M N H ha hl hT hd hdr
    (hds.trans (hmin z hz)) hB hD hb'
  have hlong : Continuous (longWeight «ω» α) := (continuous_const.sub hα).mul (hω.continuous.pow 2)
  obtain ⟨U,hU⟩ := (isCompact_Icc (a:=-T) (b:=T)).exists_bound_of_continuousOn hω.continuous.continuousOn
  obtain ⟨J,hJ⟩ := (isCompact_Icc (a:=-T) (b:=T)).exists_bound_of_continuousOn hlong.continuousOn
  have hu : 0 ≤ U := (norm_nonneg _).trans (hU 0 ⟨neg_nonpos.mpr hT,hT⟩)
  have hj : 0 ≤ J := (norm_nonneg _).trans (hJ 0 ⟨neg_nonpos.mpr hT,hT⟩)
  have hsub : tsupport (Function.uncurry B) ⊆ Metric.closedBall z r :=
    fun _ hy => Metric.mem_closedBall.mpr ((hb' _ hy).trans (by linarith))
  let L := Real.sqrt (testCost K C A U J T (footprint B) a b)
  refine ⟨L+1,by unfold L; positivity,?_⟩
  filter_upwards [hk',hfields,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)]
    with h hq hf' hh hh' R hR hS hW hV
  have hpos : 0 < h := hh
  obtain ⟨Q,hact,hbound⟩ := hq
  obtain ⟨P,hP,hker,hest⟩ := hdiag _ (footprint_compact hB) K C A U J hK.le hC.le hA hu hj
    a b h hpos (le_of_lt hh') χ «ω» α R hR hS hω.continuous hα hs hev
    (fun t h => by simpa [Real.norm_eq_abs] using hU t h) hleft
    (fun t h => by simpa [Real.norm_eq_abs] using hJ t h)
    z hz _ _ hsub hsub _ _ hf'.first hf'.second hf'.support hf'.miss hf'.left hf'.right
    hW hV Q hact hbound
  exact ⟨P,hP,hker,hest.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right zero_le_one) (by positivity))⟩

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
