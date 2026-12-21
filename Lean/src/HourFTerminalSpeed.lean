import HourFTerminalEven
import ScRealization

noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap FourierTransform
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.Terminal
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
open Helmholtz.P1S4Actual (Pure fixedOp lift)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.P1S4Local (cutoff truncate cutoff_one cutoff_zero cutoff_mult)
open Helmholtz.Interfaces (Pair Smoothing LimitUniqueness Trajectory)
open Helmholtz.ShortSymbol (Symbol)


open Helmholtz.P1S4Resolvent (IsResolvent)
open Helmholtz.P1S4Spectrum (coordinate)

/-- Finite propagation for the real wave operator, used in main.tex
at the wave-speed step of Lemma 4.2. A spectral representation and
a single bounded cosine at frequency s are given. In particular this
does not supply a frequency cutoff, Schrödinger group, h-gain, or
weighted remainder. The operator graph is the maximal realization of
−h² m^(-1/2) Δ m^(-1/2). -/
def FiniteSpeed : Prop :=
  ∀ (m : Plane → ℝ) (c M h : ℝ), 0 < c → 0 < M → 0 < h →
    ContDiff ℝ ∞ m → (∀ x, c ≤ m x ∧ m x ≤ M) →
    ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {Φ : Coordinates μ} {p : Ω → ℝ},
      SFinite μ → Function.Surjective Φ → Measurable p → (∀ ξ, 0 ≤ p ξ) →
      (∀ x y : Signal, Helmholtz.P1S4Resolvent.Graph m h x y ↔ spectralGraph Φ p x y) →
      ∀ (s : ℝ) (C : Op), Mult Φ (cosineFactor p s) C →
      ∀ S > 0, ∀ f : Signal, (∀ᵐ y : Plane, y ∉ ball S → f y = 0) →
        ∀ᵐ y : Plane, S+2*π*h/Real.sqrt c*|s| < ‖y‖ → C f y = 0

theorem cosine_law (spec : PositiveSpectralTheorem) (speed : FiniteSpeed) : CosineLaw := by
  intro m J h c M hh hc hM hm hb hj _
  have hn (x : Plane) := hc.trans_le (hb x).1
  obtain ⟨w,_,_⟩ := choose_weights_measurable (C:=max M (1/c)) hm.continuous.measurable
    (fun x => (hb x).2.trans (le_max_left _ _)) (fun x =>
      (one_div_le_one_div_of_le hc (hb x).1).trans (le_max_right _ _))
  obtain ⟨Ω,meas,hq⟩ := realise spec w hn h
  letI := meas
  obtain ⟨μ,Φ,p,sf,onto,hp,hp₀,rep⟩ := hq
  letI := sf
  have hrep (x y : Signal) : Helmholtz.P1S4Resolvent.Graph m h x y ↔ spectralGraph Φ p x y :=
    (physical_graph w hn h x y).trans (rep _ _)
  let hi := SpectralMap.measurable_index hp hp₀
  have hJ : J = SpectralMap.act onto hi coordinate := by
    apply ContinuousLinearMap.ext
    intro f
    apply (hj _ _).mp
    rw [hrep,SpectralMap.reciprocal_graph hp₀ (SpectralMap.action onto hi coordinate)]
  obtain ⟨C,hC,hc'⟩ := cosine_multiplier onto hp
  refine ⟨C,hC,?_,?_⟩
  · intro S hs f hf s
    exact speed m c M h hc hM hh hm hb sf onto hp hp₀ hrep s _ (hc' s) S hs f hf
  · intro g hg h₀ he f k
    rw [hJ]
    exact cosine_inversion onto hp hp₀ (SpectralMap.action onto hi coordinate)
      hc' hg h₀ he f k

#print axioms cosine_law

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.Terminal
end
