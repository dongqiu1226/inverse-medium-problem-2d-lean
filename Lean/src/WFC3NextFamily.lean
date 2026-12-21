import NextD1Experiment
import NextA2Window
import HourCriticalRaw

/-! §6. The family in the diagonal argument is the full critical
class. The same fixed physical cutoff is used for every Taylor order. -/
noncomputable section
open MeasureTheory Set Filter
namespace Helmholtz.Instability.P1HS.Cone
open Helmholtz.Data Helmholtz.Critical Helmholtz.Critical.WFC0 Helmholtz.HourD
open Helmholtz.Nontrapping.ShellGain Helmholtz.Nontrapping.ShellGain.Elliptic
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (BaseKernel ScalarField)
open Strip

theorem critical_experiment {ε : ℝ} {Y : Radial.Profile}
    {μ : Measure Plane} [IsProbabilityMeasure μ] {k : ScalarField}
    (he : 0 < ε) (o : OpticalFacts) (c : ClassicalFacts Y)
    (hj : BesselNormalization Y) (ac : Arc.Analytical Y) (hk : BaseKernel μ k) :
    Arc.HasExperiment {n | small actual ε n} μ Y (1/2) 1 8 1 := by
  let S := {n | small actual ε n}
  have hb : ∀ u ∈ S, ∀ x, 1/2 ≤ u.n x ∧ u.n x ≤ 1 :=
    fun u hu x => ⟨(hu.2.2.1 x).1.le,(hu.2.2.1 x).2.1⟩
  have hesc : Escapes S := radial_escape (fun _ hu x => (hu.2.2.1 x).2.2)
  exact Arc.experiment_sobolev o c hj ac hk (by norm_num) hb hesc
    (by norm_num) zero_lt_one he.le (fun _ hu => Band.critical_prior hu)

theorem critical_raw_exists {ε : ℝ} {Y : Radial.Profile}
    {μ : Measure Plane} [IsProbabilityMeasure μ] {k : ScalarField}
    (he : 0 < ε) (o : OpticalFacts) (c : ClassicalFacts Y)
    (hj : BesselNormalization Y) (ac : Arc.Analytical Y) (hk : BaseKernel μ k) :
    ∃ (V : Operators) (G : Set (Plane → ℝ)),
      PhysicalCuts V G 8 ∧ (∀ m ∈ G, WaveWindow.Control.Eligible (1/4) m) ∧
      media {n | small actual ε n} ⊆ G ∧ RowCap {n | small actual ε n} V 1 2 ∧
      RawBlock {n | small actual ε n} V := by
  obtain ⟨G,V,u,L,K,E⟩ := critical_experiment he o c hj ac hk
  refine ⟨V,G,E.physics.cuts,?_,E.include_raw,
    E.sobolev_block he.le (fun _ hu => Band.critical_prior hu)⟩
  rw [show (1:ℝ)/4 = min (1/2) 1/2 by norm_num]
  exact E.flight.floor

#print axioms critical_raw_exists
end Helmholtz.Instability.P1HS.Cone
end
