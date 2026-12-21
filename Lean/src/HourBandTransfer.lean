import HourDMass
import HourWindowCharts

/- Use the spectral plateau to recover the physical columns at every
wave number in a smaller band. The constants are independent of the
original coefficient, which may vary with the semiclassical scale. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Set Filter MeasureTheory
open scoped Real Topology ContDiff
open Helmholtz.HourD (Operators BandGains)
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.Paper.SmoothRows (sourcePrior flatInterior scaledEmbedding gainH2)
open Helmholtz.Nontrapping.ShellGain.Elliptic (gains_on_band)
variable {Y : Radial.Profile} {G : Set (Plane → ℝ)} {D : Operators}
    {m : ℝ → Plane → ℝ} {χ : ℝ → ℝ}
    {S a b s t k₀ d A F Q K L B : ℝ}

def uniformGains (D : Operators) (G : Set (Plane → ℝ)) (m : ℝ → Plane → ℝ)
    (a b F Q R : ℝ) : Prop :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n ∈ G, (∀ x, |n x| ≤ F) → sourcePrior n (m h) h Q →
    BandGains D n (m h) a b h 2 R

theorem transfer_band (P : Physics Y G D S k₀ A d) (hs : 5 ≤ S)
    (he : ∀ n ∈ G, Eligible d n) (hg : ∀ᶠ h in 𝓝[>] (0:ℝ), m h ∈ G)
    (ha : 0 < a) (hQ : 0 ≤ Q) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hi : flatInterior 3 K) (hj : scaledEmbedding 3 L)
    (h₁ : s^2 ≤ a^2) (h₂ : b^2 ≤ t^2)
    (hχ : ∀ E ∈ Icc (a^2) (b^2), χ E = 1)
    (hB : 0 ≤ B)
    (hrow : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ E ∈ Icc (s^2) (t^2), χ E = 1 →
      ∀ x : Plane, ‖x‖ ≤ 2 → ‖D.r (m h) (Real.sqrt E/h) x‖ ≤ B) :
    uniformGains D G m a b F Q (Helmholtz.HourD.rowCost a B A
      (gainH2 K F b A (Helmholtz.Paper.SmoothRows.sourceCost Q A B a)) L) := by
  have hsml : ∀ᶠ h in 𝓝[>] (0:ℝ), k₀*h < a :=
    (show Continuous (fun h : ℝ => k₀*h) by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (show k₀*(0:ℝ)<a by simpa using ha))
  unfold uniformGains
  filter_upwards [hrow,hg,hsml,self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds zero_lt_one)] with h hr hm h₀ hh hu n hn hf hp
  have ht : 0 < h := hh
  exact gains_on_band P.cuts P.bounded he hn hm ha ht (le_of_lt hu)
    ((le_div_iff₀ ht).mpr h₀.le) (by linarith) hB hQ hK hL hf hp hi hj h₁ h₂ hχ hr
open Helmholtz.P1S4Reference (Approaches)
open Helmholtz.Concentration hiding Plane
open Helmholtz.Concentration.Virial Helmholtz.Concentration.Shortening
open Helmholtz.Concentration.Shortening.Rounding
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Nontrapping.ShellGain.Elliptic (PoissonGradient)
variable {w f : Fn} {c C C₀ T : ℝ} {«ω» : ℝ → ℝ}

theorem physical_band (ref : StaticConstruction.ReferenceRules)
    (P : Physics Y G D S k₀ A d) (H : Band χ «ω» s t T)
    (X : Exit m χ «ω» S T) (M : Motion m)
    (he : ∀ n ∈ G, Eligible d n) (hg : ∀ᶠ h in 𝓝[>] (0:ℝ), m h ∈ G)
    (hs : 5 ≤ S) (grad : PoissonGradient C) (hp : 0 ≤ C)
    (hf : CompleteFlow w) (ha : ContDiff ℝ 1 w) (hl : Approaches m w)
    (hb : Bounds w C₀) (hflat : flatOutside w 2)
    (hc : 0 < c) (hv : ∀ x : Plane, ‖x‖ ≤ 2 → Positive w f c x)
    (ha' : 0 < a) (hQ : 0 ≤ Q) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hi : flatInterior 3 K) (hj : scaledEmbedding 3 L)
    (h₁ : s^2 ≤ a^2) (h₂ : b^2 ≤ t^2)
    (hχ : ∀ E ∈ Icc (a^2) (b^2), χ E = 1) (F : ℝ) :
    ∃ R, uniformGains D G m a b F Q R := by
  obtain ⟨B,hB,hrow⟩ := smooth_mass ref P H X M
    (hg.mono fun _ hu => ⟨he _ hu,hu⟩) hs grad hp hf ha hl hb hflat hc hv
  exact ⟨_,transfer_band P hs he hg ha' hQ hK hL hi hj h₁ h₂ hχ hB hrow⟩
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
end
