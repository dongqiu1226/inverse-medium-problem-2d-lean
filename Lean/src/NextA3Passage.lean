import NextA3Dual
import NextA1Route

/-! Apply the two correction arms along each sampled trajectory. The
cost used to estimate the Gram branch is fixed before selecting the
final slice bound; this avoids feeding the latter back into its own
correction term. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late
open Set Filter MeasureTheory Causal Elliptic LongChain
open scoped Real Topology
open Helmholtz.Data (Medium)
open Helmholtz.HourD (Operators)
open Helmholtz.HourD.Flight (regularized)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap (Clock Physics Exit)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.Concentration.Virial (Coefficient)

variable {S : Set Medium} {G G' : Set Arc.Coeff} {c u τ T a b S₀ K k₀ d δ W A : ℝ}
    {χ ϑ ω α : ℝ → ℝ} {M N : ℕ} {μ : Measure Plane} [IsProbabilityMeasure μ]
    {D : Operators} {Y : Radial.Profile} {l : Plane → ℝ}

variable (p : Arc.Plan S G μ c u 2 τ T (strongRequirement T c u) χ M N)

set_option maxHeartbeats 2000000 in
theorem passage (ref : StaticConstruction.ReferenceRules) (H : Arc.Cohort S G c u A)
    (hτ : 0 < τ) (ht : τ ≤ Early.earlyTime c u)
    (P : Physics Y G' D S₀ k₀ K d) (hs : 5 ≤ S₀) (hb : TimeGap.Band χ ω a b T)
    (hϑ : Profile ϑ) (hd : 0 < δ)
    (hone : ∀ E ∈ Icc (a^2) (b^2), ∀ s, |s-E| < δ → ϑ s = 1)
    (hω : Clock ω T) (hα : Early.Split ω α τ T) (hl : plateau l (7/4) 2)
    (fl : Arc.FlightData S G G' μ d)
    (legs : ∀ {m : ℝ → Plane → ℝ}, MediumAt G' (regularized μ G) m d →
      ∃ L : Symbol, Early.Leg D m χ ω L S₀ a b T ∧ Nonempty (Exit m ϑ ω S₀ T))
    (hW : ∀ v ∈ S, Coefficient v.n W)
    (hband : Arc.PhysicalBand D μ S G' S₀ K k₀ d a b) : Passage p D a b := by
  classical
  intro j σ
  let i := p.chooseAt σ
  let m := fun h => Arc.leftAt μ (i h) h
  let n := fun h => Arc.rightAt μ (i h) h
  obtain ⟨⟨m₀⟩,⟨n₀⟩⟩ := p.moving fl σ
  obtain ⟨L,X,⟨Z⟩⟩ := legs m₀
  obtain ⟨R,Y',⟨Z'⟩⟩ := legs n₀
  let B := fun h q => lateOp m n (p.B q) (p.B q) L R χ ω α l h
  have ho := Early.output p ref.calculus Early.bilinear H le_rfl hτ ht hb hα σ
    (p.z.item j).unit m₀.motion n₀.motion
  obtain ⟨E,hE,he⟩ := Early.observed_strong p Early.bilinear H hτ ht P hs hb hα hl
    σ m₀ n₀ X Y' ho
  obtain ⟨ε,F,v,U,C,heps,hF,hU,hC,hK,hfc,hraw,hε,hboth⟩ :=
    dual p ref P hs hb hϑ hd hone hω σ m₀ n₀ X Y' Z Z' fl.unit hW hband
  obtain ⟨x⟩ := X.exit
  obtain ⟨y⟩ := Y'.exit
  have hp (q : Fin N) :
      ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ k : ℕ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ D ≥ B₀,
        ‖B h q‖ ≤ D ∧ ‖B h q - (B h q).comp (p.P h)‖ ≤ D*h ∧
        RapidAt (p.gauge j) 2 (p.gap j) (k:ℝ) h (B h q) := by
    obtain ⟨_,hz⟩ := ho.stage q
    have hq := Early.fits p hs q
    exact hz.long_all Early.bilinear P hb m₀ n₀ x y hs (strong_ready p j)
      ((p.nearby σ).mono fun _ h => h.2.1) ho.first ho.second hq hq X.fits.1 Y'.fits.1
      (ho.diagonal q) (ho.localShort q) hl (hα.zero hτ) (hα.boundary ht) (strong_pad p j)
  choose B₀ hB₀ hg using hp
  obtain ⟨b₀,_,hb₀⟩ := Arc.common_large B₀
  refine ⟨max (max b₀ p.C) (max E (correctedCost E a b E C T U disk)),?_⟩
  intro k
  filter_upwards [he,hboth,small_radius,p.nearby σ,eventually_all.mpr (fun q => hg q k)]
    with h hread hdual hr hnear htail V hV
  simp only [_root_.max_le_iff] at hV
  have hq (q : Fin N) := htail q V ((hb₀ q).trans hV.1.1)
  exact corrected p.inv P.classical hdual.1 heps hU hF hC hK hE.le hr.2
    (hW _ (i h).property.1) (hW _ (i h).property.2.1)
    hfc hraw hε hV.2.2 hV.1.2 hV.2.1 hnear.1 (hread E le_rfl) hdual.2
    (fun q => (hq q).1) (fun q => (hq q).2.1) (fun q => (hq q).2.2)

end Helmholtz.Nontrapping.ShellGain.Late
end
