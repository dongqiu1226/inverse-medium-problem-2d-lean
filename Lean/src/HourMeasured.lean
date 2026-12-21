import HourTerminalWindow
import HourAGram
import HourCStaticClosure

/- Use the very same outgoing operator in the spectral jump and the
measurement. Each weight and each angular representative is chosen
once per coefficient. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Causal
open Set MeasureTheory Filter
open scoped Topology Real ContDiff
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Helmholtz.HourD (Operators positive_rows)
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.P1S4Actual (Pure)
open Helmholtz.Interfaces (Smoothing)
variable {Y : Radial.Profile} {G : Set (Plane → ℝ)} {D : Operators}
    {m n : ℝ → Plane → ℝ} {χ «ω» : ℝ → ℝ} {l : Plane → ℝ}
    {h a b S T A d k₀ : ℝ} {B J : Symbol}

theorem widen_loss {W : Kernel} {R U : ResolvingRows} {C L s : ℝ}
    (hW : windowLoss a b h s C χ «ω» R U W) (hc : C ≤ L) (hh : 0 < h) :
    windowLoss a b h s L χ «ω» R U W := by
  constructor
  · intro E hE x y
    exact (hW.1 E hE x y).trans (mul_le_mul_of_nonneg_right hc (by positivity))
  intro E hE x y
  exact (hW.2 E hE x y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity))

def observedPair (D : Operators) (S h : ℝ) (B J : Symbol) {u v : Plane → ℝ}
    (w : Weights u) (z : Weights v) : FieldPair :=
  (observed w h (D.V u) S B,observed z h (D.V v) S J)

theorem actual_gram (P : Physics Y G D S k₀ A d) (H : TimeGap.Band χ «ω» a b T)
    (X : Exit m χ «ω» S T) (Z : Exit n χ «ω» S T) (hm : Smoothing m) (hn : Smoothing n)
    (hg : ∀ᶠ h in 𝓝[>] (0:ℝ), Eligible d (m h) ∧ m h ∈ G)
    (hg' : ∀ᶠ h in 𝓝[>] (0:ℝ), Eligible d (n h) ∧ n h ∈ G)
    (hB : Pure B) (hJ : Pure J)
    (h₁ : ∀ x ∈ footprint B, ‖x‖ + 1 ≤ S) (h₂ : ∀ x ∈ footprint J, ‖x‖ + 1 ≤ S)
    (hdiag : ∀ C : ℝ, 0 ≤ C → DiagonalEstimate m n B J χ «ω» a b C)
    (hl : plateau l (3/2) 2) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∃ (w : Weights (m h)) (z : Weights (n h)) (W Q : LongChain.Op)
        (g : GramBranch Q W a b h),
        let R := observedPair D S h B J w z
        ‖W‖ ≤ d⁻¹ ∧ g.s = D.r (m h) ∧ g.t = D.r (n h) ∧ g.χ = χ ∧ g.l = l ∧
        g.m = m h ∧ g.n = n h ∧ g.κ = (fun _ _ => 1) ∧
        measuresRows χ R g.M ∧ ‖g.M‖ ≤ 4*π*h*L ∧
        kernelAction Q (productKernel a b h χ R
          (inputRows h (fun _ _ => 1) l (m h) (n h) (D.r (m h)) (D.r (n h)))) := by
  obtain ⟨C,hC,hc⟩ := physical_window P H X hm hg hB hB h₁ h₁ 0
  obtain ⟨F,hF,hf⟩ := physical_window P H Z hn hg' hJ hJ h₂ h₂ 0
  obtain ⟨L,hL,ht⟩ := measured_branches (hdiag (C+F) (add_nonneg hC hF)) H.profile hl
  refine ⟨L,hL,?_⟩
  filter_upwards [ht,hg,hg',hc,hf,self_mem_nhdsWithin] with s hs hm' hn' hc' hf' hh
  have hp : 0 < s := hh
  obtain ⟨⟨w⟩,hw⟩ := hc'
  obtain ⟨⟨z⟩,hz⟩ := hf'
  simp only [Nat.cast_zero] at hw hz
  have hu := positive_rows P.classical P.lower P.radius P.cuts hm'.2 hm'.1
  have hv := positive_rows P.classical P.lower P.radius P.cuts hn'.2 hn'.1
  have cm := hm'.1.1.continuous
  have cn := hn'.1.1.continuous
  have hcr := observed_profile H.profile (observed_positive P.cuts hm'.2 w hB hp cm hu)
    (observed_positive P.cuts hn'.2 z hJ hp cn hv)
  obtain ⟨W,hW,hw'⟩ := weight_map cm cn P.lower hm'.1.2.1 hn'.1.2.1
  obtain ⟨Q,g,he⟩ := hs (observedPair D S s B J w z) hcr
    (fun x hx => trace_zero hB hp w _ hx)
    (widen_loss (hw w) (le_add_of_nonneg_right hF) hp)
    (widen_loss (hz z) (le_add_of_nonneg_left hC) hp)
    cm cn (fun x => P.lower.trans_le (hm'.1.2.1 x)) (fun x => P.lower.trans_le (hn'.1.2.1 x))
    _ _ hu hv W hw' (fun _ _ => 1)
  exact ⟨w,z,W,Q,g,hW,he⟩
end Helmholtz.Nontrapping.ShellGain.Causal
end
