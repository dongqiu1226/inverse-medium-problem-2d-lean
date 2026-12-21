import HourTimeEstimate
import HourFSpectralPositive

/- The two errors have quite different sources. The compressed
resolvent uses the outgoing estimate on the physical disk. The
uncompressed spectral tail uses time Fourier decay only. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Set MeasureTheory Filter
open scoped Real Topology ContDiff ComplexConjugate InnerProduct
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.HourD (ClassicalFacts PhysicalCuts BoundedCuts Operators)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.P1S4Actual (Pure fixedRow)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.Direct.Cut (Synthesis)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Φ : Coordinates μ} {p : Ω → ℝ} {χ «ω» : ℝ → ℝ}
    {h T S a A b C M d k₀ : ℝ} {Q : Op} {U : ℝ → Op} {m : ℝ → Plane → ℝ}
    {Y : Radial.Profile} {G : Set (Plane → ℝ)} {D : Operators}
open Helmholtz.Interfaces (Smoothing)
variable {B L : Symbol} {F K : ℝ} {J : Set ℝ}

theorem actual_window (c : ClassicalFacts Y) (lap : FreeLAP Y)
    (hc : PhysicalCuts D G S) (hb : BoundedCuts D G S k₀ A)
    (hd : 0 < d) (hm : Smoothing m) (hM : 0 ≤ M)
    (ha : 0 < a) (hab : a ≤ b) (hS : 3/2 < S)
    (H : Profile χ) (hw : ContDiff ℝ ∞ «ω») (hk : HasCompactSupport «ω»)
    (h0 : «ω» 0 = 1) (he : ∀ t, «ω» (-t) = «ω» t) (ht : 0 ≤ T) (ht' : ∀ t, T ≤ |t| → «ω» t = 0)
    (hj : IsOpen J) (hs : tsupport χ ⊆ J) (hj' : J ⊆ Icc (a^2) (b^2))
    (hB : Pure B) (hL : Pure L)
    (h₁ : ∀ x ∈ footprint B, ‖x‖ + 1 ≤ S) (h₂ : ∀ x ∈ footprint L, ‖x‖ + 1 ≤ S)
    (n : ℕ) (hF : 0 ≤ F) (hK : 0 ≤ K) :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      Eligible d (m h) → m h ∈ G → (∀ x, |m h x - 1| ≤ M) →
      ∀ w : Weights (m h), ‖w.T‖ ≤ F →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
        {Φ : Coordinates μ} {p : Ω → ℝ} {U : ℝ → Op} {Q : Op},
      Function.Surjective Φ → Measurable p →
      (∀ x y, operator w h x y ↔ spectralGraph Φ p x y) →
      (∀ t, Mult Φ (phase p (1*t) h) (U t)) →
      Mult Φ (fun ξ => (χ (p ξ):ℂ)) Q →
      freeReturn Y w U Q «ω» a b h T S (K*h^(n+3)) →
      windowLoss a b h n Z χ «ω» (observed w h (D.V (m h)) S B)
        (observed w h (D.V (m h)) S L) (fieldKernel m B L χ h) := by
  obtain ⟨X,hX,hx⟩ := weighted_rows hB hL S ha hab hb.nonneg hM hF hK n
  obtain ⟨Y₀,hY,hy⟩ := averaged_loss H hm hB hL h₁ h₂ hw.continuous hk he (n+1)
  obtain ⟨Z,hZ,hz⟩ := full_window hm hB hL H hw hk hj hs hj' n (add_nonneg hX hY)
  have hsml : ∀ᶠ h in 𝓝[>] (0:ℝ), k₀*h < a :=
    (show Continuous (fun s : ℝ => k₀*s) by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (show k₀ * (0:ℝ) < a by simpa using ha))
  refine ⟨Z,hZ,?_⟩
  filter_upwards [hsml,self_mem_nhdsWithin,hy,hz,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds zero_lt_one)] with h h₀ hh hY₀ hz' hu
  intro hel hg hM' w hW Ω inst μ Φ p U Q onto hp rep ev hQ hr
  have hp' : 0 < h := hh
  have hq := spectral_propagator_unrestricted w (fun x => hd.trans_le (hel.2.1 x))
    onto hp rep ev hQ H.smooth.continuous H.compact H.positive
  have hw' : ContDiff ℝ 1 «ω» := hw.of_le (by simp)
  apply hz'
  intro E hE x y
  have hE' := hj' hE
  have hcut := cut_jump c lap hc hb hd hel hg hM' ha hab hp' (le_of_lt hu)
    ((le_div_iff₀ hp').mpr h₀.le) hS w onto hp rep ev hQ H hq hw' h0 ht ht'
    (by positivity) hr B L E hE' x y
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (averaged m B L S h χ «ω» E x y) _).trans
    (add_le_add (hcut.trans (hx h hp' _ hW E hE' x y)) (hY₀ E x y))

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
end
