import HourAC11
import HourGramPhysical
import Helmholtz.P1S4DTruncate

/-!
Apply the diagonal Gram estimate to the actual testing map. Uniqueness
of that map is proved as equality of linear maps, independently of
the L² representatives used in the two correction terms.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Causal
open Set Filter Topology MeasureTheory ContinuousLinearMap
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.P1S4Actual (physical)
open Helmholtz.P1S4RawProp (side hub)
open Helmholtz.P1S4Resolvent (operator)
open Helmholtz.WFA3 (CutPair)
open Helmholtz.ShortSymbol (Symbol)
open scoped Real ComplexConjugate

variable {a b h T A C D R l ε : ℝ} {m n : ℝ → Plane → ℝ}
    {χ ϑ ω : ℝ → ℝ} {U : FieldPair} {B : Set Phase}
    {M N : Signal →L[ℂ] BandData a b}

theorem unique_measurement (hm : measuresRows χ U M) (hn : measuresRows χ U N) : M = N := by
  obtain ⟨K,hK,hM⟩ := hm
  obtain ⟨K',hK',hN⟩ := hn
  have he : K = K' := funext fun x => Lp.ext (Filter.EventuallyEq.trans (hM x) (Filter.EventuallyEq.symm (hN x)))
  subst K'
  have ha : adjoint M = adjoint N :=
    ContinuousLinearMap.ext fun v => Lp.ext (Filter.EventuallyEq.trans (hK v) (Filter.EventuallyEq.symm (hK' v)))
  simpa only [adjoint_adjoint] using congrArg (fun V : BandData a b →L[ℂ] Signal => adjoint V) ha

theorem diagonal_norm {L J : Symbol} (hd : DiagonalEstimate m n L J χ ω a b A) :
    ∃ P : ℝ, 0 < P ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ R : FieldPair, Continuous (bandProfile χ R) →
      (∀ x ∉ footprint L, ∀ E, R.1 E x = 0) →
      windowLoss a b h 0 A χ ω R.1 R.1 (fieldKernel m L L χ h) →
      windowLoss a b h 0 A χ ω R.2 R.2 (fieldKernel n J J χ h) →
      ∀ M : Signal →L[ℂ] BandData a b, measuresRows χ R M → ‖M‖ ≤ 4*π*h*P := by
  obtain ⟨P,hP,H⟩ := hd
  refine ⟨P,hP,?_⟩
  filter_upwards [H] with h h₀ R hc hs h₁ h₂ M hm
  obtain ⟨N,hn,_,he⟩ := h₀ R hc hs h₁ h₂
  rwa [unique_measurement hm hn]

theorem outer_field (L : CutPair B R l) (m : ℝ → Plane → ℝ) (χ : ℝ → ℝ) (h : ℝ) :
    outerLeg L m χ h = fieldKernel m L.incoming L.out χ h := by
  funext t x y
  simp only [outerLeg,side,CutPair.W,fieldKernel,Helmholtz.P1S4Actual.physical,Helmholtz.P1S4Embed.kernel,
    inner_conj_symm,← adjoint_inner_right,Helmholtz.P1S4Resolvent.operator,Helmholtz.P1S4Local.wave_adjoint]

theorem middle_field (J : CutPair B R l) (m : ℝ → Plane → ℝ) (ϑ : ℝ → ℝ) (h : ℝ) :
    adjKernel (centerLeg J m ϑ h) = fieldKernel m J.out J.incoming ϑ h := by
  funext t x y
  simp [adjKernel,centerLeg,hub,CutPair.W,fieldKernel]

variable {Ω : Set Plane} {s t : ResolvingRows} {W : Kernel} {rev : Bool}

theorem fixed_comparison (L J N : CutPair B R l)
    (hM : measuresRows χ (orderRows rev s t) M)
    (hs : ∀ x ∉ Ω, ∀ E, s E x = 0)
    (hω : Continuous ω) (hk : ∀ t ∉ times T, ω t = 0)
    (hu : ∀ t ∈ times T, |ω t| ≤ A)
    {v w : ResolvingRows}
    (h₁ : DiskDensity a b h A χ ω Ω s v (m h) (fieldKernel m L.incoming L.out χ h))
    (h₂ : DiskDensity a b h A χ ω Ω t w (n h) (fieldKernel n N.incoming N.out χ h))
    (hw : ∀ E x y, ‖x‖ ≤ 2 → ‖y‖ ≤ 2 →
      W E x y = upperTime h ω (fieldKernel m J.out J.incoming ϑ h) E x y) :
    Comparison rev T h A Ω χ ω s t v w (m h) (n h)
      (outerLeg L m χ h) (centerLeg J m ϑ h) (outerLeg N n χ h) W M := by
  refine ⟨hM,hs,hω,hk,hu,?_,?_,?_⟩
  · rwa [outer_field]
  · rwa [outer_field]
  · intro E _ z y hz hy
    rw [middle_field]
    exact hw E y z hy hz

end Helmholtz.Nontrapping.ShellGain.Causal
end
