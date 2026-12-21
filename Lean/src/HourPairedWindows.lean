import HourSharedClock
import HourCStaticQuantizer

/- Common choices for the diagonal branch and the two outer factors.
The broad cutoffs L and N are chosen before narrowing B and J to
a small phase cone. The outgoing measurements agree literally. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Causal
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

def Fits (S : ℝ) (L : Symbol) := Pure L ∧ ∀ x ∈ footprint L, ‖x‖+1 ≤ S

def OuterDensity (D : Operators) (m : ℝ → Plane → ℝ) (S a b : ℝ) (χ ω : ℝ → ℝ)
    (L : Symbol) :=
  ∀ B : Symbol, Fits S B → ∃ Z : ℝ, 0 ≤ Z ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
    ∀ w : Weights (m h), ∀ Ω : Set Plane, DiskDensity a b h Z χ ω Ω
      (observed w h (D.V (m h)) S B) (D.r (m h)) (m h) (fieldKernel m B L χ h)

structure MediumAt (G : Set (Plane → ℝ)) (U : ClassAt) (m : ℝ → Plane → ℝ) (d : ℝ) where
  motion : Motion m
  admitted : ∀ᶠ h in 𝓝[>] (0:ℝ), Eligible d (m h) ∧ m h ∈ G
  family : ∀ᶠ h in 𝓝[>] (0:ℝ), m h ∈ U h

theorem outer_choice (ref : StaticConstruction.ReferenceRules)
    (P : Physics Y G D S k₀ A d) (H : TimeGap.Band χ ω a b T)
    (H' : TimeGap.Band ϑ ω a b T) (he : ∀ E ∈ tsupport χ, ϑ E = 1)
    (ready : Ready U S T χ ω) (ready' : Ready U S T ϑ ω)
    (M : MediumAt G U m d) (hs : 5 ≤ S) (grad : PoissonGradient C) (hp : 0 ≤ C) :
    Nonempty (Exit m χ ω S T) ∧ ∃ L, Fits S L ∧ OuterDensity D m S a b χ ω L := by
  have hf : ∀ᶠ h in 𝓝[>] (0:ℝ), m h ∈ U h ∧ Eligible d (m h) :=
    M.family.and (M.admitted.mono fun _ hx => hx.1)
  obtain ⟨X⟩ := ready M.motion d hf
  obtain ⟨X'⟩ := ready' M.motion d hf
  obtain ⟨L,hL,hb,h⟩ := physical_disk_density ref P H H' he X X' M.motion M.admitted hs grad hp
  exact ⟨⟨X⟩,L,⟨hL,hb⟩,fun B hb => h B hb.1 hb.2⟩

theorem paired_windows (ref : StaticConstruction.ReferenceRules)
    (P : Physics Y G D S k₀ A d) (H : TimeGap.Energy χ a b) (H' : TimeGap.Energy ϑ a b)
    (he : ∀ E ∈ tsupport χ, ϑ E = 1) (speed : Terminal.FiniteSpeed)
    (hg : compactEscape U) (hs : 5 ≤ S) (grad : PoissonGradient C) (hp : 0 ≤ C)
    (hl : plateau l (3/2) 2) :
    ∃ (T : ℝ) (ω : ℝ → ℝ), TimeGap.Clock ω T ∧
    ∀ {m n : ℝ → Plane → ℝ}, MediumAt G U m d → MediumAt G U n d →
      ∃ L N : Symbol, Fits S L ∧ Fits S N ∧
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
  obtain ⟨⟨X⟩,L,hL,hx⟩ := outer_choice ref P (H.band hω) (H'.band hω) he hr hr' M hs grad hp
  obtain ⟨⟨Z⟩,N,hN,hy⟩ := outer_choice ref P (H.band hω) (H'.band hω) he hr hr' O hs grad hp
  refine ⟨L,N,hL,hN,?_⟩
  intro B J hB hJ hd
  obtain ⟨F,hF,hf⟩ := actual_gram P (H.band hω) X Z M.motion.smooth O.motion.smooth M.admitted
    O.admitted hB.1 hJ.1 hB.2 hJ.2 hd hl
  obtain ⟨V,hV,hv⟩ := hx B hB
  obtain ⟨Y₀,hY,hu⟩ := hy J hJ
  refine ⟨F,V,Y₀,hF,hV,hY,?_⟩
  filter_upwards [hf,hv,hu] with h hf' hv' hu'
  obtain ⟨w,z,W,Q,g,hg'⟩ := hf'
  exact ⟨w,z,W,Q,g,hv' w,hu' z,hg'⟩
end Helmholtz.Nontrapping.ShellGain.Causal
end
