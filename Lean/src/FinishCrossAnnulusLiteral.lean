import FinishCrossAnnulusBand
import FinishCrossAnnulusUniform

/-! §4.7–4.8 (C). Equality of the actual long kernel with the positive
energy integral (product) of the same left quantization used for the
measured test, minus the short integral. No choice of representatives
depends on the desired decay order. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late.LongJets
open Set Filter MeasureTheory Measured Causal LongChain
open scoped Topology ContDiff Real
open Helmholtz.Data (Medium)
open Helmholtz.HourD (Operators positive_rows)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open TimeGap (Energy Physics observed trace_identity)
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 768
set_option maxHeartbeats 2000000

variable {S : Set Medium} {G U : Set Arc.Coeff} {c u τ T a b S₀ K k₀ d L h : ℝ}
    {χ «ω» α : ℝ → ℝ} {M N : ℕ} {μ : Measure Plane} [IsProbabilityMeasure μ]
    {D : Operators} {Y : Radial.Profile} {l m n : Plane → ℝ} {B : Symbol}

def liftSymbol (B : Symbol) : CSymbol := fun x ξ => (B x ξ:ℂ)

private theorem lift_fits (hb : Causal.Fits S₀ B) : cFits S₀ (liftSymbol B) := by
  have hs : tsupport (Function.uncurry (liftSymbol B)) ⊆ tsupport (Function.uncurry B) :=
    tsupport_comp_subset (g:=Complex.ofReal) Complex.ofReal_zero (Function.uncurry B)
  exact ⟨⟨Complex.ofRealCLM.contDiff.comp hb.1.smooth,hb.1.compact.comp_left
    Complex.ofReal_zero⟩,fun z hz => hb.2 z.1 ⟨z,hs hz,rfl⟩⟩

private theorem observed_paper (P : Physics Y U D S₀ k₀ K d) (hm : m ∈ U)
    (he : Eligible d m) (w : Weights m) (hb : Causal.Fits S₀ B)
    (hh : 0 < h) {E : ℝ} (hE : 0 < E) (x : Plane) :
    observed w h (D.V m) S₀ B E x =
      paperRow S₀ h (liftSymbol B) m (D.r m) E x := by
  have hu := positive_rows P.classical P.lower P.radius P.cuts hm he
  rw [trace_identity P.cuts hm w hb.1 hh he.1.continuous hu hE,
    paperRow_disk (lift_fits hb)]
  rfl

private theorem actual_paper (P : Physics Y U D S₀ k₀ K d)
    (hm : m ∈ U) (hn : n ∈ U) (he : Eligible d m) (he' : Eligible d n)
    (w : Weights m) (z : Weights n) (hb : Causal.Fits S₀ B)
    (hh : 0 < h) (H : TimeGap.Band χ «ω» a b T) (l : Plane → ℝ) :
    spectralKernel D S₀ a b h χ l B w z =
      paperKernel D m n (liftSymbol B) (liftSymbol B) χ l S₀ h := by
  have ht := interior_maximal H.bounds H.interior
  rw [interior_Icc] at ht
  have hc : Energy χ a b := ⟨H.pos,H.order,H.profile,H.cover.trans ht⟩
  funext x y
  rw [spectralKernel,product_positive hc,paperKernel]
  apply congrArg ((h:ℂ)^2 * ·)
  apply setIntegral_congr_fun measurableSet_Ioi
  intro E hE
  have hp : 0 < E := hE
  simp only [energyFiber,observedPair,spectralRows,inputRows,maskPair,plane_mask_row,
    observed_paper P hm he w hb hh hp,observed_paper P hn he' z hb hh hp]

variable (p : Arc.Plan S G μ c u 2 τ T (strongRequirement T c u) χ M N)

def Literal (D : Operators) (S₀ a b : ℝ) («ω» α : ℝ → ℝ) (l : Plane → ℝ) :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i : Subtype (nearClass S p.δ),
    ∀ (w : Weights (Arc.leftAt μ i h)) (z : Weights (Arc.rightAt μ i h)) (q : Fin N),
      let m := Arc.leftAt μ i
      let n := Arc.rightAt μ i
      let B := liftSymbol (p.B q)
      exactLongK D S₀ a b m n (p.B q) χ «ω» α l h w z =
        fun x y => paperKernel D (m h) (n h) B B χ l S₀ h x y -
          Early.restrictedKernel m n (p.B q) χ (shortWeight «ω» α) l h x y

theorem literal (E : Arc.Experiment S G U μ Y D c u L S₀ K k₀ d)
    (H : TimeGap.Band χ «ω» a b T) (α : ℝ → ℝ) (l : Plane → ℝ) :
    Literal p D S₀ a b «ω» α l := by
  obtain ⟨δ,hδ,hδ'⟩ := E.flight.member
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)]
    with h hh hsmall i w z q
  have ht : h ∈ Ioc (0:ℝ) δ := ⟨hh,(show h < δ from hsmall).le⟩
  have hm : Arc.leftAt μ i h ∈ U := hδ' _ ⟨i.val.1,i.property.1,rfl⟩ h ht
  have hn : Arc.rightAt μ i h ∈ U := hδ' _ ⟨i.val.2,i.property.2.1,rfl⟩ h ht
  have he := actual_paper E.physics hm hn (E.flight.floor _ hm) (E.flight.floor _ hn)
    w z (Early.fits p E.size q) hh H l
  funext x y
  rw [exactLongK,he]

#print axioms literal
end Helmholtz.Nontrapping.ShellGain.Late.LongJets
end
