import NextA3Collect
import NextA2Green

/-! The high-frequency source comparison may be used along any sequence
of input fields. Its defect has continuous representatives at exactly
the scales where the Green transform is needed. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late
open Set Filter MeasureTheory Causal
open scoped Real Topology
open Helmholtz.Data (Medium)
open Helmholtz.HourD (Operators)
open Helmholtz.HourD.Flight (ClassAt)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.P1S4Actual (Pure)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.Concentration.Virial (Coefficient)
open Helmholtz.Paper.SmoothRows (smoothAt)

variable {G : Set Arc.Coeff} {T a b S K k₀ d δ W ε : ℝ}
    {ϑ ω : ℝ → ℝ} {μ : Measure Plane} [IsProbabilityMeasure μ]
    {D : Operators} {Y : Radial.Profile} {U : ClassAt}
    {m : ℝ → Plane → ℝ} {p : ℝ → Medium}

theorem small_radius : ∀ᶠ h in 𝓝[>] (0:ℝ), h ≤ 1 ∧ radius h ≤ 1/2 := by
  obtain ⟨t,ht,H⟩ := radius_small (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1))] with h hh hs hu
  exact ⟨(show h < 1 from hu).le,(H h hh hs).2⟩

theorem source (ref : StaticConstruction.ClassicalRules) (P : Physics Y G D S k₀ K d)
    (hs : 5 ≤ S) (ha : 0 < a) (hb : a ≤ b) (hϑ : Profile ϑ) (hd : 0 < δ)
    (hone : ∀ E ∈ Icc (a^2) (b^2), ∀ s, |s-E| < δ → ϑ s = 1)
    (hω : Clock ω T) (X : Exit m ϑ ω S T) (M : MediumAt G U m d)
    (F : FilterChoice (turn*ε)) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1)
    (hcoeff : ∀ h, Coefficient (p h).n W)
    (hm : ∀ h, m h = smoothAt μ (p h).n h) :
    ∃ (J : Symbol) (C₀ : ℝ), Pure J ∧ 0 ≤ C₀ ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ C ≥ C₀,
        SourceWindow D μ F (p h).n a b h C ω (fieldKernel m J J ϑ h) := by
  let q := fun h => F.defect μ h (p h).n
  have hq : ∀ᶠ h in 𝓝[>] (0:ℝ), Continuous (q h) := by
    filter_upwards [self_mem_nhdsWithin,small_radius,M.admitted] with h hh ht hg
    have hc : Continuous (smoothAt μ (p h).n h) := by
      rw [← hm h]
      exact hg.1.1.continuous
    exact (filtered_defect F hμ hh ht.1 ht.2 (hcoeff h)
      (fun x hx => (p h).exterior x hx.le) hc le_rfl le_rfl).2.1
  obtain ⟨J,C₀,hJ,hC,h⟩ :=
    source_window ref P hs ha hb hϑ hd hone hω X M.motion M.admitted hq
  refine ⟨J,C₀,hJ,hC,?_⟩
  filter_upwards [h] with t ht C hc
  obtain ⟨V,hv,hv',hue⟩ := ht C hc
  rw [hm t] at hv
  exact ⟨V,hv,hv',hue⟩

end Helmholtz.Nontrapping.ShellGain.Late
end
