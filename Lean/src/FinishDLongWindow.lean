import FinishDLongDensity

/-! Keep the terminal symbol outside the quantifier on the
order. This is the spatially masked Stone estimate needed when
subtracting the short part from the exact spectral product. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late
open Set MeasureTheory Filter Causal
open scoped Topology Real
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Helmholtz.Nontrapping.ShellGain.Elliptic (PoissonGradient)
open Helmholtz.HourD (Operators)
open Helmholtz.HourD.Flight (ClassAt)
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.P1S4Actual (Pure)
open Helmholtz.ShortSymbol (Symbol)

variable {Y : Radial.Profile} {G : Set (Plane → ℝ)} {D : Operators} {U : ClassAt}
    {m : ℝ → Plane → ℝ} {χ ϑ ω : ℝ → ℝ} {l : Plane → ℝ}
    {a b S T A d k₀ C : ℝ} {B L : Symbol}

structure SpectralLeg (D : Operators) (m : ℝ → Plane → ℝ) (χ ω : ℝ → ℝ)
    (l : Plane → ℝ) (L : Symbol) (S a b T : ℝ) : Prop where
  exit : Nonempty (Exit m χ ω S T)
  fits : Causal.Fits S L
  broad : Early.Broad m χ T S L
  windows : ∀ B, Causal.Fits S B → ∀ k : ℕ, ∃ Q : ℝ, 0 ≤ Q ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
    Nonempty (Weights (m h)) ∧ ∀ w : Weights (m h),
      windowLoss a b h k Q χ ω (observed w h (D.V (m h)) S B)
        (maskRow h (fun _ _ => 1) (planeMask l) (m h) (D.r (m h)))
        (fieldKernel m B (trim l L) χ h)

theorem spectral_leg (ref : StaticConstruction.ReferenceRules)
    (P : Physics Y G D S k₀ A d) (H : TimeGap.Band χ ω a b T)
    (H' : TimeGap.Band ϑ ω a b T) (he : ∀ E ∈ tsupport χ, ϑ E = 1)
    (ready : TimeGap.Ready U S T χ ω) (ready' : TimeGap.Ready U S T ϑ ω)
    (M : MediumAt G U m d) (hs : 5 ≤ S) (grad : PoissonGradient C) (hp : 0 ≤ C)
    (hLambda : plateau l (21/16) (23/16)) :
    ∃ L, SpectralLeg D m χ ω l L S a b T := by
  have hf : ∀ᶠ h in 𝓝[>] (0:ℝ), m h ∈ U h ∧ Eligible d (m h) :=
    M.family.and (M.admitted.mono fun _ hx => hx.1)
  obtain ⟨X⟩ := ready M.motion d hf
  obtain ⟨X'⟩ := ready' M.motion d hf
  have hs' : 4 ≤ S := by linarith
  obtain ⟨J,hJ,hl,hχl⟩ := Early.nested_localization ref.classical M.motion H.profile
    H'.profile he hs' H.length
  obtain ⟨L,hL,hl',heq⟩ := disk_symbol hJ hs
  obtain ⟨_,F,_,hF,hw⟩ := weight_uniform M.motion.smooth
  obtain ⟨x,hx⟩ := H.profile.smooth.continuous.norm.exists_forall_ge_of_hasCompactSupport
    H.profile.compact.norm
  have hχ (E : ℝ) : |χ E| ≤ ‖χ x‖ := hx E
  refine ⟨L,⟨X⟩,⟨hL,hl'⟩,⟨J,hJ,hχl,heq⟩,?_⟩
  rintro B ⟨hB,h₁⟩ k
  obtain ⟨K,hK,hk⟩ := point_gain P H' X' M.motion.smooth M.admitted hs' hJ hl grad hp (k+4)
  obtain ⟨V,hV,hv⟩ := observed_size H.pos H.order hB hF P.bounded
  obtain ⟨Z,hZ,hz⟩ := TimeGap.physical_window P H X M.motion.smooth M.admitted hB hL h₁ hl' k
  have hsml : ∀ᶠ h in 𝓝[>] (0:ℝ), k₀*h < a :=
    (show Continuous (fun s : ℝ => k₀*s) by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (show k₀*(0:ℝ) < a by simpa using H.pos))
  have hcost : 0 ≤ densityCost ‖χ x‖ V K + Z := by unfold densityCost; positivity
  refine ⟨densityCost ‖χ x‖ V K + Z + Z,add_nonneg hcost hZ,?_⟩
  filter_upwards [hk,hw,M.admitted,hz,hsml,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds H.pos)]
    with s hk' hw' hg' hz' hsa hh ht
  refine ⟨hz'.1,?_⟩
  intro w
  have h : 0 < s := hh
  have hr := hv s h (le_of_lt ht) ((le_div_iff₀ h).mpr hsa.le) _ hg'.2 w (hw'.2.2 w)
  refine masked_window_order k h hcost hZ hLambda hL ?_ (hz'.2 w) _
  refine disk_order k h hK hV hχ hr ?_ (hz'.2 w)
  intro E hE hne y hy
  rw [observed_eq w _ (heq s h y hy)]
  exact hk' w E hE (he E (subset_tsupport χ hne)) y hy

end Helmholtz.Nontrapping.ShellGain.Late
end
