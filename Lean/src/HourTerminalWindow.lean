import HourTraceProfile
import HourDReturn
import ScRealization

/- Actual outgoing and propagating operators in the same representation.
Neither the realization space nor the spectral multipliers have to be
chosen continuously in h. Only their bounds are used. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.HourD (ClassicalFacts Operators PhysicalCuts BoundedCuts)
open Helmholtz.Paper.Window (coneSymbol HankelProfile)
open Helmholtz.Paper.WKB (DivergenceRule)
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.P1S4Actual (Pure)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.Interfaces (Smoothing)
variable {Y : Radial.Profile} {G : Set (Plane → ℝ)} {D : Operators}
    {m : ℝ → Plane → ℝ} {χ «ω» : ℝ → ℝ} {J : Set ℝ}
    {h a b S T T₀ r R A d k₀ : ℝ} {B L ψ : Symbol} {W : Op} {F : ℝ → ℂ}

structure Exit (m : ℝ → Plane → ℝ) (χ «ω» : ℝ → ℝ) (S T : ℝ) where
  start : ℝ
  radius : ℝ
  freq : ℝ
  symbol : Symbol
  weight : Op
  outside : S < radius
  high : 0 < freq
  cone : coneSymbol radius freq 1 (coneLift symbol)
  pure : Pure symbol
  action : spatial (decayWeight 1) weight
  late : ∀ t ∈ Ioc 0 T, deriv «ω» t ≠ 0 → start ≤ t
  decay : terminalRapid m χ symbol weight S start T

structure Band (χ «ω» : ℝ → ℝ) (a b T : ℝ) where
  inside : Set ℝ
  pos : 0 < a
  order : a ≤ b
  profile : Profile χ
  smooth : ContDiff ℝ ∞ «ω»
  compact : HasCompactSupport «ω»
  unit : «ω» 0 = 1
  even : ∀ t, «ω» (-t) = «ω» t
  length : 0 ≤ T
  stop : ∀ t, T ≤ |t| → «ω» t = 0
  interior : IsOpen inside
  cover : tsupport χ ⊆ inside
  bounds : inside ⊆ Icc (a^2) (b^2)

structure Physics (Y : Radial.Profile) (G : Set (Plane → ℝ)) (D : Operators)
    (S k₀ A d : ℝ) : Prop where
  classical : ClassicalFacts Y
  lap : FreeLAP Y
  spectral : PositiveSpectralTheorem
  divergence : DivergenceRule
  asymptotic : ∃ F, HankelProfile 1 (Y 0) F
  cuts : PhysicalCuts D G S
  bounded : BoundedCuts D G S k₀ A
  lower : 0 < d
  radius : 3/2 < S

theorem weight_uniform (hm : Smoothing m) :
    ∃ M J : ℝ, 0 ≤ M ∧ 0 ≤ J ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      (∀ x, |m h x - 1| ≤ M) ∧ Nonempty (Weights (m h)) ∧
      ∀ w : Weights (m h), ‖w.T‖ ≤ J := by
  obtain ⟨d,C,hd,hC,h⟩ := hm.1
  let K := max C d⁻¹
  refine ⟨C+1,Real.sqrt K,by positivity,Real.sqrt_nonneg _,?_⟩
  filter_upwards [h] with s hs
  obtain ⟨v,hv,_⟩ := choose_weights_measurable hs.1.continuous.measurable
    (fun x => (hs.2 x).2.trans (le_max_left C d⁻¹))
    (fun x => (one_div_le_one_div_of_le hd (hs.2 x).1).trans (by
      rw [one_div]; exact le_max_right C d⁻¹))
  refine ⟨fun x => abs_le.mpr ?_,⟨v⟩,fun w => ?_⟩
  · constructor <;> linarith [(hs.2 x).1,(hs.2 x).2]
  · rw [weights_unique w v]
    exact hv

theorem physical_window (P : Physics Y G D S k₀ A d) (H : Band χ «ω» a b T)
    (X : Exit m χ «ω» S T) (hm : Smoothing m)
    (hg : ∀ᶠ h in 𝓝[>] (0:ℝ), Eligible d (m h) ∧ m h ∈ G)
    (hB : Pure B) (hL : Pure L)
    (h₁ : ∀ x ∈ footprint B, ‖x‖ + 1 ≤ S) (h₂ : ∀ x ∈ footprint L, ‖x‖ + 1 ≤ S)
    (n : ℕ) :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      Nonempty (Weights (m h)) ∧ ∀ w : Weights (m h),
        windowLoss a b h n Z χ «ω» (observed w h (D.V (m h)) S B)
          (observed w h (D.V (m h)) S L) (fieldKernel m B L χ h) := by
  obtain ⟨F,hf⟩ := P.asymptotic
  obtain ⟨M,J,hM,hJ,hw⟩ := weight_uniform hm
  obtain ⟨K,hK,hr⟩ := actual_return P.classical P.divergence hf X.cone P.radius X.outside
    X.high H.pos b H.length (H.smooth.of_le (by simp)) X.late X.pure X.action X.decay
    H.profile P.lower hJ n
  obtain ⟨Z,hZ,hz⟩ := actual_window P.classical P.lap P.cuts P.bounded P.lower hm hM
    H.pos H.order P.radius H.profile H.smooth H.compact H.unit H.even H.length H.stop
    H.interior H.cover H.bounds hB hL h₁ h₂ n hJ hK
  refine ⟨Z,hZ,?_⟩
  filter_upwards [hg,hw,hr,hz] with s hs hv hu hx
  refine ⟨hv.2.1,fun w => ?_⟩
  have hn (x : Plane) := P.lower.trans_le (hs.1.2.1 x)
  obtain ⟨Ω,meas,hq⟩ := realise P.spectral w hn s
  letI := meas
  obtain ⟨μ,Φ,p,_,onto,hp,hp₀,rep⟩ := hq
  obtain ⟨U,Q,ev,hQ,_⟩ := spectral_window_exists w hn onto hp hp₀ rep
    H.profile.smooth.continuous H.profile.compact H.profile.positive
  exact hx hs.1 hs.2 hv.1 w (hv.2.2 w) onto hp rep ev hQ
    (hu hs.1 w (hv.2.2 w) onto hp rep ev hQ)

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
end
