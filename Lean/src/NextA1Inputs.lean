import NextA1Nesting
import HourPairedWindows

/-!
Retain the simultaneous localization after picking the two disk symbols.
The choices precede all narrow output patches, so any subsequent finite
cover uses the same broad inputs. The proof tracks the extra witnesses
through the constructions of HourDiskDensity and HourPairedWindows.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early
open Helmholtz.Nontrapping.ShellGain.Causal
open Set MeasureTheory Filter
open scoped Topology Real
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Helmholtz.Nontrapping.ShellGain.Elliptic (PoissonGradient)
open Helmholtz.HourD (Operators)
open Helmholtz.HourD.Flight (ClassAt compactEscape)
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.P1S4Actual (Pure)
open Helmholtz.ShortSymbol (Symbol)
variable {Y : Radial.Profile} {G : Set (Plane → ℝ)} {D : Operators} {U : ClassAt}
    {m n : ℝ → Plane → ℝ} {χ ϑ ω : ℝ → ℝ} {l : Plane → ℝ}
    {a b S T A d k₀ C : ℝ} {B J L N : Symbol}

theorem density_with_broad (ref : StaticConstruction.ReferenceRules)
    (P : Physics Y G D S k₀ A d) (H : TimeGap.Band χ ω a b T)
    (H' : TimeGap.Band ϑ ω a b T) (he : ∀ E ∈ tsupport χ, ϑ E = 1)
    (X : Exit m χ ω S T) (X' : Exit m ϑ ω S T) (M : Motion m)
    (hg : ∀ᶠ h in 𝓝[>] (0:ℝ), Eligible d (m h) ∧ m h ∈ G)
    (hs : 5 ≤ S) (grad : PoissonGradient C) (hp : 0 ≤ C) :
    ∃ L : Symbol, Fits S L ∧ Broad m χ T S L ∧ OuterDensity D m S a b χ ω L := by
  have hs' : 4 ≤ S := by linarith
  obtain ⟨J,hJ,hl,hχl⟩ := nested_localization ref.classical M H.profile H'.profile he hs' H.length
  obtain ⟨L,hL,hl',heq⟩ := disk_symbol hJ hs
  obtain ⟨K,hK,hk⟩ := point_gain P H' X' M.smooth hg hs' hJ hl grad hp 11
  obtain ⟨_,F,_,hF,hw⟩ := weight_uniform M.smooth
  obtain ⟨x,hx⟩ := H.profile.smooth.continuous.norm.exists_forall_ge_of_hasCompactSupport
    H.profile.compact.norm
  have hχ (E : ℝ) : |χ E| ≤ ‖χ x‖ := hx E
  refine ⟨L,⟨hL,hl'⟩,⟨J,hJ,hχl,heq⟩,?_⟩
  rintro B ⟨hB,h₁⟩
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

theorem outer_broad (ref : StaticConstruction.ReferenceRules)
    (P : Physics Y G D S k₀ A d) (H : TimeGap.Band χ ω a b T)
    (H' : TimeGap.Band ϑ ω a b T) (he : ∀ E ∈ tsupport χ, ϑ E = 1)
    (ready : Ready U S T χ ω) (ready' : Ready U S T ϑ ω)
    (M : MediumAt G U m d) (hs : 5 ≤ S) (grad : PoissonGradient C) (hp : 0 ≤ C) :
    Nonempty (Exit m χ ω S T) ∧ ∃ L, Fits S L ∧ Broad m χ T S L ∧ OuterDensity D m S a b χ ω L := by
  have hf : ∀ᶠ h in 𝓝[>] (0:ℝ), m h ∈ U h ∧ Eligible d (m h) :=
    M.family.and (M.admitted.mono fun _ hx => hx.1)
  obtain ⟨X⟩ := ready M.motion d hf
  obtain ⟨X'⟩ := ready' M.motion d hf
  obtain ⟨L,hL,hb,h⟩ := density_with_broad ref P H H' he X X' M.motion M.admitted hs grad hp
  exact ⟨⟨X⟩,L,hL,hb,h⟩

theorem broad_windows (ref : StaticConstruction.ReferenceRules)
    (P : Physics Y G D S k₀ A d) (H : TimeGap.Energy χ a b) (H' : TimeGap.Energy ϑ a b)
    (he : ∀ E ∈ tsupport χ, ϑ E = 1) (speed : Terminal.FiniteSpeed)
    (hg : compactEscape U) (hs : 5 ≤ S) (grad : PoissonGradient C) (hp : 0 ≤ C)
    (hl : plateau l (3/2) 2) :
    ∃ (T : ℝ) (ω : ℝ → ℝ), TimeGap.Clock ω T ∧
    ∀ {m n : ℝ → Plane → ℝ}, MediumAt G U m d → MediumAt G U n d →
      ∃ L N : Symbol, Fits S L ∧ Fits S N ∧ Broad m χ T S L ∧ Broad n χ T S N ∧
      ∀ B J : Symbol, Fits S B → Fits S J →
      (∀ R : ℝ, 0 ≤ R → DiagonalEstimate m n B J χ ω a b R) →
      ∃ F X Y₀ : ℝ, 0 < F ∧ 0 ≤ X ∧ 0 ≤ Y₀ ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∃ (w : Weights (m h)) (z : Weights (n h)) (W Q : LongChain.Op)
        (g : GramBranch Q W a b h),
        let R := observedPair D S h B J w z
        (∀ Ω, DiskDensity a b h X χ ω Ω R.1 (D.r (m h)) (m h) (fieldKernel m B L χ h)) ∧
        (∀ Ω, DiskDensity a b h Y₀ χ ω Ω R.2 (D.r (n h)) (n h) (fieldKernel n J N χ h)) ∧
        ‖W‖ ≤ d⁻¹ ∧ g.s = D.r (m h) ∧ g.t = D.r (n h) ∧ g.χ = χ ∧ g.l = l ∧
        g.m = m h ∧ g.n = n h ∧ g.κ = (fun _ _ => 1) ∧
        measuresRows χ R g.M ∧ ‖g.M‖ ≤ 4*π*h*F ∧
        kernelAction Q (productKernel a b h χ R
          (inputRows h (fun _ _ => 1) l (m h) (n h) (D.r (m h)) (D.r (n h)))) := by
  obtain ⟨T,ω,hω,hr,hr'⟩ := shared_clock ref P.spectral speed hg P.radius H H'
  refine ⟨T,ω,hω,?_⟩
  intro m n M O
  obtain ⟨⟨X⟩,L,hL,hm,hx⟩ := outer_broad ref P (H.band hω) (H'.band hω) he hr hr' M hs grad hp
  obtain ⟨⟨Z⟩,N,hN,hn,hy⟩ := outer_broad ref P (H.band hω) (H'.band hω) he hr hr' O hs grad hp
  refine ⟨L,N,hL,hN,hm,hn,?_⟩
  intro B J hB hJ hd
  obtain ⟨F,hF,hf⟩ := actual_gram P (H.band hω) X Z M.motion.smooth O.motion.smooth M.admitted
    O.admitted hB.1 hJ.1 hB.2 hJ.2 hd hl
  obtain ⟨V,hV,hv⟩ := hx B hB
  obtain ⟨Y₀,hY,hu⟩ := hy J hJ
  refine ⟨F,V,Y₀,hF,hV,hY,?_⟩
  filter_upwards [hf,hv,hu] with h hf' hv' hu'
  obtain ⟨w,z,W,Q,g,hg'⟩ := hf'
  exact ⟨w,z,W,Q,g,hv' w,hu' z,hg'⟩
end Helmholtz.Nontrapping.ShellGain.Early
end
