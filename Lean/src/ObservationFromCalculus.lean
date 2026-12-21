import FromCalculus
import TwoOrdersFromProfile
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Measured
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Helmholtz.Data (Medium)
open Helmholtz.HourD (Operators limits CoreOptics ClassicalFacts BesselNormalization)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Concentration.Virial (convergesC1)
open Helmholtz.Concentration.Shortening.Rounding.Coarse (Nontrapping)
open Helmholtz.Nontrapping.PhysicalPrior (C11 Sobolev)
open Helmholtz.StaticConstruction.Standard
open Helmholtz.Paper.Window (HankelProfile)
open Helmholtz.Paper.WKB (TwoOrders)
open Helmholtz.Main.Evaluation (Interior Homogeneous all_real_orders)
open Helmholtz.Main (RealC11 PlaneH52 prior_h52 prior_c11 escapes_of_limits)
open Helmholtz.Paper.SmoothRows (smoothAt)
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 2400

open Helmholtz.StaticConstruction.Standard.Fixed.Euclidean.LocalDegree
open Helmholtz.Concentration.Shortening.Rounding.Evolution (SurfaceTheorem SignedCollar)
open Helmholtz.Concentration.Shortening.Rounding.Trace (SmoothComposition)
open Helmholtz.Main.Evaluation.DiskScale (LaplaceInterior LocalEmbedding physical_interior)

theorem observation_from_calculus {A : Set Medium} {l u M : ℝ} {Y : Radial.Profile}
    {Q : Quantizer} (shortening : SurfaceTheorem) (tube : SignedCollar)
    (composition : SmoothComposition) (c : ClassicalFacts Y)
    {d j : ℕ} (hG : ScalarGreen) (lq : Fixed.Euclidean.Linear Q) (left : Fixed.Left Q)
    (hQ : WeakFourier Q d) (ht : BinaryTaylor Q j) (g : Fixed.Euclidean.Positive Q)
    (H : LaplaceInterior) (E : LocalEmbedding)
    (speed : Terminal.FiniteSpeed) (lap : FreeLAP Y) (spec : PositiveSpectralTheorem)
    (hankel : ∃ F, HankelProfile 1 (Y 0) F)
    (hl : 0 < l) (hu : ∀ n ∈ A, ∀ x, l ≤ n.n x ∧ n.n x ≤ u)
    (hn : ∀ m ∈ limits A l u, Nontrapping m) (hM : 0 ≤ M)
    (hp : (∀ n ∈ A, RealC11 M n) ∨ (∀ n ∈ A, PlaneH52 M n))
    {Z : Set Phase} (hk : IsCompact Z) (hz : ∀ z ∈ Z, z.2 ≠ 0) :
    ∃ (S : ℝ) (D : Operators) (V : ℝ), 5 ≤ S ∧ (∀ z ∈ Z, ‖z.1‖+2 ≤ S) ∧
      (∃ (U : Set Arc.Coeff) (J K : ℝ),
        Arc.Experiment A (limits A l u) U Arc.stencilLaw Y D l V J S K 1 (min l 1/2)) ∧
      Arc.LocalClocks A D S ∧ Arc.FullDiskRows D Arc.stencilLaw A ∧
      ComplexGram.PrescribedBand A Z D S ∧
      Arc.PaperLongFamily A (limits A l u) Arc.stencilLaw D l V S ∧
      ∀ w : Arc.Coeff, ContDiff ℝ 1 w →
        (∃ v : ℕ → Medium, (∀ i, v i ∈ A) ∧ convergesC1 (fun i => (v i).n) w) →
        ∀ (a b : ℝ) (χ : ℝ → ℝ), TimeGap.Energy χ a b →
          PaperAt D Arc.stencilLaw A w Z χ S a b := by
  obtain ⟨V,hV⟩ := hankel
  obtain ⟨e,q⟩ := physical_interior H E
  have o : CoreOptics := ⟨Helmholtz.Concentration.Shortening.Rounding.Coarse.Peano.linearPeano,
    shortening,tube,composition⟩
  exact common_observation o c
    (Helmholtz.Instability.P1HS.Cone.Source.BesselFlux.normalization c)
    (Helmholtz.Main.HankelJets.two_orders c.relations c.hankel hV)
    (physical_rules hG lq left hQ ht g) e q speed lap spec ⟨V,hV⟩ hl hu hn hM hp hk hz

#print axioms observation_from_calculus
end Helmholtz.Nontrapping.ShellGain.Measured
end
