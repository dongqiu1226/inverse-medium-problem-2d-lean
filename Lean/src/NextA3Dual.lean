import NextA3Source
import NextA2Ray

/-! Both directions of the correction. Choose the spectral comparison
cost first, then the uniform three-kernel cost. The latter is maximized
over the finite output patches only. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late
open Set Filter MeasureTheory Causal Elliptic
open scoped Real Topology
open Helmholtz.Data (Medium)
open Helmholtz.HourD (Operators)
open Helmholtz.HourD.Flight (ClassAt)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.Concentration.Virial (Coefficient)

variable {S : Set Medium} {G G' : Set Arc.Coeff} {c u τ T a b S₀ K k₀ d δ W : ℝ}
    {χ ϑ ω : ℝ → ℝ} {M N : ℕ} {μ : Measure Plane} [IsProbabilityMeasure μ]
    {D : Operators} {Y : Radial.Profile} {U : ClassAt} {L R : Symbol}

variable (p : Arc.Plan S G μ c u 2 τ T (strongRequirement T c u) χ M N) {j : Fin M}

set_option maxHeartbeats 1500000 in
theorem dual (ref : StaticConstruction.ReferenceRules)
    (P : Physics Y G' D S₀ k₀ K d) (hs : 5 ≤ S₀) (H : TimeGap.Band χ ω a b T)
    (hϑ : Profile ϑ) (hd : 0 < δ)
    (hone : ∀ E ∈ Icc (a^2) (b^2), ∀ s, |s-E| < δ → ϑ s = 1)
    (hω : Clock ω T) (σ : ℝ → p.At j)
    (m₀ : MediumAt G' U (fun h => Arc.leftAt μ (p.chooseAt σ h) h) d)
    (n₀ : MediumAt G' U (fun h => Arc.rightAt μ (p.chooseAt σ h) h) d)
    (X : Early.Leg D (fun h => Arc.leftAt μ (p.chooseAt σ h) h) χ ω L S₀ a b T)
    (Y' : Early.Leg D (fun h => Arc.rightAt μ (p.chooseAt σ h) h) χ ω R S₀ a b T)
    (Z : Exit (fun h => Arc.leftAt μ (p.chooseAt σ h) h) ϑ ω S₀ T)
    (Z' : Exit (fun h => Arc.rightAt μ (p.chooseAt σ h) h) ϑ ω S₀ T)
    (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ 1) (hW : ∀ v ∈ S, Coefficient v.n W)
    (hband : Arc.PhysicalBand D μ S G' S₀ K k₀ d a b) :
    let m := fun h => Arc.leftAt μ (p.chooseAt σ h) h
    let n := fun h => Arc.rightAt μ (p.chooseAt σ h) h
    ∃ (ε : ℝ) (F : FilterChoice (turn*ε)) (v : Shape) (A C : ℝ),
      0 < ε ∧ v.Compatible (turn*ε) F ∧ 0 ≤ A ∧ 1 ≤ C ∧ K*b ≤ C ∧
      F.cost W ≤ C ∧ rawCost W ≤ A ∧ (turn*ε)^(-1/4:ℝ) ≤ C ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ),
        PairBand D μ (p.chooseAt σ h).val G' S₀ K k₀ d a b h C ∧
        ∀ q, Dual D μ F v m n (p.chooseAt σ h).val (p.B q) S₀ a b T h A C χ := by
  classical
  let i := p.chooseAt σ
  let m := fun h => Arc.leftAt μ (i h) h
  let n := fun h => Arc.rightAt μ (i h) h
  let r := (p.z.item j).radius
  have chain : Early.ChainReady (p.z.w j) Arc.seedSet T r := (p.z.item j).extra.2.1
  have hr : 0 < r := chain.pos
  let ε := r / (16*π)
  have he : 0 < ε := by unfold ε; positivity
  have he' : 8*π*ε < r := by
    rw [show 8*π*ε = r/2 by unfold ε; field_simp; ring]
    exact half_lt_self hr
  obtain ⟨v⟩ := shape_exists
  obtain ⟨F,hF⟩ := v.choose (mul_pos turn_pos he)
  obtain ⟨J,c₁,hJ,h₁,hw⟩ := source (p:=fun h => (i h).val.1)
    ref.classical P hs H.pos H.order hϑ hd hone hω Z m₀ F hμ
    (fun h => hW _ (i h).property.1) (fun _ => rfl)
  obtain ⟨J',c₂,hJ',h₂,hw'⟩ := source (p:=fun h => (i h).val.2)
    ref.classical P hs H.pos H.order hϑ hd hone hω Z' n₀ F hμ
    (fun h => hW _ (i h).property.2.1) (fun _ => rfl)
  obtain ⟨b₀,hb₀⟩ := hband
  let C := max (max (max 1 (K*b)) (F.cost W))
    (max (max c₁ c₂) (max b₀ ((turn*ε)^(-1/4:ℝ))))
  have hc : max (max (max 1 (K*b)) (F.cost W))
      (max (max c₁ c₂) (max b₀ ((turn*ε)^(-1/4:ℝ)))) ≤ C := le_rfl
  simp only [_root_.max_le_iff] at hc
  obtain ⟨⟨⟨hc,hk⟩,hf⟩,⟨⟨hc₁,hc₂⟩,hb,hε⟩⟩ := hc
  have patch (q : Fin N) :
      ∃ A : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ B ≥ A,
        Dual D μ F v m n (i h).val (p.B q) S₀ a b T h B C χ := by
    obtain ⟨z,hz,hq⟩ := strong_close p j q
    have left := Early.robust_uniform ref.calculus chain hω.length m₀.motion n₀.motion
      ((p.nearby σ).mono fun _ h => h.2) v he he' H.profile hϑ (p.cover.pure q)
      X.fits.1 hJ hJ Y'.fits.1 hz hq
    have right := Early.robust_uniform ref.calculus chain hω.length n₀.motion m₀.motion
      ((p.nearby σ).mono fun _ h => h.2.symm) v he he' H.profile hϑ (p.cover.pure q)
      Y'.fits.1 hJ' hJ' X.fits.1 hz hq
    have hfit : Causal.Fits S₀ (p.B q) :=
      ⟨p.cover.pure q,fun x hx => by linarith [p.cover.inside q x hx]⟩
    obtain ⟨x,_,hx⟩ := direction (v:=fun h => (i h).val.1.n) (w:=fun h => (i h).val.2.n)
      X Y' hω hfit (p.cover.inside q) (fun _ => rfl) (fun _ => rfl)
      left (hw.mono fun _ h => h C hc₁) false
    obtain ⟨y,_,hy⟩ := direction (v:=fun h => (i h).val.2.n) (w:=fun h => (i h).val.1.n)
      Y' X hω hfit (p.cover.inside q) (fun _ => rfl) (fun _ => rfl)
      right (hw'.mono fun _ h => h C hc₂) true
    refine ⟨max x y,?_⟩
    filter_upwards [hx,hy] with h hu hv B hB
    exact ⟨hu B ((le_max_left _ _).trans hB),hv B ((le_max_right _ _).trans hB)⟩
  choose A hA using patch
  obtain ⟨a₀,ha₀,ha⟩ := Arc.common_large A
  refine ⟨ε,F,v,max a₀ (rawCost W),C,he,hF,(zero_le_one.trans ha₀).trans (le_max_left _ _),
    hc,hk,hf,le_max_right _ _,hε,?_⟩
  filter_upwards [hb₀,eventually_all.mpr hA] with h ht hu
  exact ⟨ht C hb (i h).val (i h).property.1 (i h).property.2.1,
    fun q => hu q _ ((ha q).trans (le_max_left _ _))⟩

end Helmholtz.Nontrapping.ShellGain.Late
end
