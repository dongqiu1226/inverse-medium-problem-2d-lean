import HourDensityReplace
import HourDPointGain
import HourCStaticZ

/- The outer spectral window covers the support of the testing
profile. Use its plateau only for the unmasked physical input. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Causal
open Set MeasureTheory Filter
open scoped Topology Real
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Helmholtz.Nontrapping.ShellGain.Elliptic (PoissonGradient)
open Helmholtz.HourD (Operators)
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.P1S4Actual (Pure fixedRow)
open Helmholtz.ShortSymbol (Symbol)
variable {Y : Radial.Profile} {G : Set (Plane → ℝ)} {D : Operators}
    {m : ℝ → Plane → ℝ} {χ ϑ ω : ℝ → ℝ}
    {a b S T A d k₀ C : ℝ} {B : Symbol}

theorem physical_disk_density (ref : StaticConstruction.ReferenceRules)
    (P : Physics Y G D S k₀ A d) (H : TimeGap.Band χ ω a b T)
    (H' : TimeGap.Band ϑ ω a b T) (he : ∀ E ∈ tsupport χ, ϑ E = 1)
    (X : Exit m χ ω S T) (X' : Exit m ϑ ω S T) (M : Motion m)
    (hg : ∀ᶠ h in 𝓝[>] (0:ℝ), Eligible d (m h) ∧ m h ∈ G)
    (hs : 5 ≤ S) (grad : PoissonGradient C) (hp : 0 ≤ C) :
    ∃ L : Symbol, Pure L ∧ (∀ x ∈ footprint L, ‖x‖+1 ≤ S) ∧
      ∀ B : Symbol, Pure B → (∀ x ∈ footprint B, ‖x‖+1 ≤ S) →
      ∃ Z : ℝ, 0 ≤ Z ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
        ∀ w : Weights (m h), ∀ Ω : Set Plane, DiskDensity a b h Z χ ω Ω
          (observed w h (D.V (m h)) S B) (D.r (m h)) (m h) (fieldKernel m B L χ h) := by
  have hs' : 4 ≤ S := by linarith
  obtain ⟨J,hJ,hl⟩ := localized_symbol ref.classical M H'.profile hs' H.length
  obtain ⟨L,hL,hl',heq⟩ := disk_symbol hJ hs
  obtain ⟨K,hK,hk⟩ := point_gain P H' X' M.smooth hg hs' hJ hl grad hp 11
  obtain ⟨_,F,_,hF,hw⟩ := weight_uniform M.smooth
  obtain ⟨x,hx⟩ := H.profile.smooth.continuous.norm.exists_forall_ge_of_hasCompactSupport
    H.profile.compact.norm
  have hχ (E : ℝ) : |χ E| ≤ ‖χ x‖ := hx E
  refine ⟨L,hL,hl',?_⟩
  intro B hB h₁
  obtain ⟨U,hU,hu⟩ := observed_size H.pos H.order hB hF P.bounded
  obtain ⟨Z,hZ,hz⟩ := physical_window P H X M.smooth hg hB hL h₁ hl' 7
  have hsml : ∀ᶠ h in 𝓝[>] (0:ℝ), k₀*h < a :=
    (show Continuous (fun s : ℝ => k₀*s) by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (show k₀*(0:ℝ) < a by simpa using H.pos))
  refine ⟨densityCost ‖χ x‖ U K + Z,by unfold densityCost;positivity,?_⟩
  filter_upwards [hk,hw,hg,hz,hsml,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds H.pos)]
    with s hk' hw' hg' hz' hsa hh ht w Ω
  have h : 0 < s := hh
  have hr := hu s h (le_of_lt ht) ((le_div_iff₀ h).mpr hsa.le) _ hg'.2 w (hw'.2.2 w)
  refine replace_disk h hK hU hχ hr ?_ (hz'.2 w) Ω
  intro E hE hne y hy
  rw [observed_eq w _ (heq s h y hy)]
  exact hk' w E hE (he E (subset_tsupport χ hne)) y hy
end Helmholtz.Nontrapping.ShellGain.Causal
end
