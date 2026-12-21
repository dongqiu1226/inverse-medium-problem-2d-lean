import NextA1Split

/-!
A single disk symbol and a single terminal exit are chosen for a medium
before any output patch. The same mask is used in the comparison at all
energies, including the complement of the measurement band.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early

open Set MeasureTheory Filter
open scoped Topology Real InnerProduct ContDiff
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Helmholtz.Nontrapping.ShellGain.Causal
open Helmholtz.Nontrapping.ShellGain.Elliptic (PoissonGradient)
open Helmholtz.HourD (Operators positive_rows)
open Helmholtz.HourD.Flight (ClassAt compactEscape)
open Helmholtz.P1S4Actual (Pure physical_bound)
open Helmholtz.ShortSymbol (Symbol)

structure Leg (D : Operators) (m : ℝ → Plane → ℝ) (χ «ω» : ℝ → ℝ)
    (L : Symbol) (S a b T : ℝ) : Prop where
  exit : Nonempty (Exit m χ «ω» S T)
  fits : Fits S L
  broad : Broad m χ T S L
  density : OuterDensity D m S a b χ «ω» L

variable {Y : Radial.Profile} {G : Set (Plane → ℝ)} {D : Operators} {U : ClassAt}
    {m n : ℝ → Plane → ℝ} {χ «ω» ϑ α : ℝ → ℝ} {l : Plane → ℝ}
    {a b S T A d k₀ C : ℝ} {B J L N : Symbol}

theorem choose_legs (ref : StaticConstruction.ReferenceRules)
    (P : Physics Y G D S k₀ A d) (H : Energy χ a b) (H' : Energy ϑ a b)
    (he : ∀ E ∈ tsupport χ, ϑ E = 1) (speed : Terminal.FiniteSpeed)
    (hg : compactEscape U) (hs : 5 ≤ S) (grad : PoissonGradient C) (hp : 0 ≤ C) :
    ∃ (T : ℝ) («ω» : ℝ → ℝ), Clock «ω» T ∧
      ∀ {m : ℝ → Plane → ℝ}, MediumAt G U m d →
      ∃ L : Symbol, Leg D m χ «ω» L S a b T := by
  obtain ⟨T,«ω»,hω,hr,hr'⟩ := shared_clock ref P.spectral speed hg P.radius H H'
  refine ⟨T,«ω»,hω,?_⟩
  intro m M
  obtain ⟨X,L,hL,hw,hd⟩ :=
    outer_broad ref P (H.band hω) (H'.band hω) he hr hr' M hs grad hp
  exact ⟨L,X,hL,hw,hd⟩

theorem Leg.window (X : Leg D m χ «ω» L S a b T) (P : Physics Y G D S k₀ A d)
    (H : TimeGap.Band χ «ω» a b T) (M : MediumAt G U m d)
    (hB : Fits S B) (hl : plateau l (3/2) 2) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ w : Weights (m h),
      windowLoss a b h 7 Q χ «ω» (observed w h (D.V (m h)) S B)
        (maskRow h (fun _ _ => 1) (planeMask l) (m h) (D.r (m h)))
        (fieldKernel m B (trim l L) χ h) := by
  obtain ⟨u⟩ := X.exit
  obtain ⟨Q,hQ,hq⟩ := X.density B hB
  obtain ⟨Z,hZ,hz⟩ := physical_window P H u M.motion.smooth M.admitted hB.1 X.fits.1
    hB.2 X.fits.2 7
  refine ⟨Q+Z,by positivity,?_⟩
  filter_upwards [hq,hz,self_mem_nhdsWithin] with h hq hz hh w
  exact masked_window hh hQ hZ hl X.fits.1 (hq w univ) (hz.2 w) _

theorem Leg.continuous (P : Physics Y G D S k₀ A d) (H : TimeGap.Band χ «ω» a b T)
    (M : MediumAt G U m d) (O : MediumAt G U n d) (hB : Pure B) (hJ : Pure J) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (w : Weights (m h)) (z : Weights (n h)),
      Continuous (bandProfile χ (observedPair D S h B J w z)) := by
  filter_upwards [M.admitted,O.admitted,self_mem_nhdsWithin] with s hm hn hh w z
  have hu := positive_rows P.classical P.lower P.radius P.cuts hm.2 hm.1
  have hv := positive_rows P.classical P.lower P.radius P.cuts hn.2 hn.1
  exact observed_profile H.profile
    (observed_positive P.cuts hm.2 w hB hh hm.1.1.continuous hu)
    (observed_positive P.cuts hn.2 z hJ hh hn.1.1.continuous hv)

theorem stopped (H : TimeGap.Band χ «ω» a b T) (t : ℝ) (ht : t ∉ Icc (-T) T) : «ω» t = 0 :=
  H.stop t (le_of_not_ge (fun h => ht (abs_le.mp h)))

theorem short_support (H : TimeGap.Band χ «ω» a b T) (α : ℝ → ℝ) (t : ℝ)
    (ht : shortWeight «ω» α t ≠ 0) : |t| ≤ T := by
  by_contra hn
  exact ht (by simp [shortWeight,H.stop t (le_of_not_ge hn)])

theorem field_cap (m : ℝ → Plane → ℝ) (H : TimeGap.Band χ «ω» a b T)
    (hb : Pure B) (hL : Pure L) :
    ∃ C : ℝ, 0 < C ∧ ∀ h > 0, ∀ t x y, ‖fieldKernel m B L χ h t x y‖ ≤ C*(h⁻¹)^2 := by
  obtain ⟨C,hC,hc⟩ := physical_bound (m:=m) hb hL H.profile
  exact ⟨C,hC,fun h hh t x y => by rw [inv_pow];exact hc h hh t (x,y)⟩

end Helmholtz.Nontrapping.ShellGain.Early
end
