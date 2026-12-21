import MainTheorems
import DirectRows41
noncomputable section
open Set Filter MeasureTheory
open Helmholtz.Data Helmholtz.HourD
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.StaticConstruction.Standard
open Helmholtz.Nontrapping.ShellGain
open Helmholtz.Nontrapping.PhysicalPrior
open Helmholtz.Nontrapping.ShellGain.Elliptic
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Paper.Window (HankelProfile)

open Helmholtz.Simple.Diff.Regularization
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Concentration.Shortening.Rounding.Trace (contrast lifted powerEnergy)
open Helmholtz.Concentration.Shortening.Rounding.Evolution (SurfaceTheorem SignedCollar)
open Helmholtz.Nontrapping.ShellGain.Annulus (Annular general)
open Helmholtz.Concentration.Shortening.Rounding.Trace (SmoothComposition)
open scoped ContDiff Topology
namespace Helmholtz.Main
set_option maxHeartbeats 4000000

theorem stability_and_block {Y : Radial.Profile} {Q : Quantizer}
    (shortening : SurfaceTheorem) (tube : SignedCollar) (composition : SmoothComposition)
    (c : ClassicalFacts Y) (p : Fixed.Left Q) (z : Fixed.Composition Q)
    (f : Fixed.Functional Q) (t : Fixed.ScalarTaylor) (l : Fixed.Lower Q)
    (speed : Terminal.FiniteSpeed) (lap : FreeLAP Y) (spec : PositiveSpectralTheorem)
    (hankel : ∃ V, HankelProfile 1 (Y 0) V) (poisson : B8.PoissonRegularity) :
    PhysicalStability ∧ Block41.Proposition41 := by
  have o : CoreOptics := ⟨Peano.linearPeano,shortening,tube,composition⟩
  have hj := Helmholtz.Instability.P1HS.Cone.Source.BesselFlux.normalization c
  obtain ⟨F,hF,uniq⟩ := one_map (B8.fixed_from_poisson c poisson)
    (Helmholtz.Instability.P1HS.Cone.Source.exterior_proved c) c
  refine ⟨?_, Block41.Rows41.direct shortening tube composition c p z f t l speed lap spec hankel poisson⟩
  have rates := nontrapping_part o c hj p z f t l speed lap spec hankel hF
  have transfer {S : Set Medium} {s r q : ℝ} (h : PaperRates S F s r q) :
      UniformRates S s r q := by
    apply h.uniform_of_readings
    intro m hm G g k hk
    obtain ⟨_,_,_,_,_,reg,_⟩ := h.geometry
    exact uniq {m} (singleton_subset_iff.mpr (reg m hm).1) G g m (mem_singleton m) k hk
  have uniform : UniformNontrapping := by
    intro S a b M ha hb he hM
    obtain ⟨h₁,h₂⟩ := rates S a b M ha hb he hM
    exact ⟨fun hp => transfer (h₁ hp), fun hp => transfer (h₂ hp)⟩
  intro S
  constructor
  · intro h
    obtain ⟨a,b,M,ha,hM,hb,hn,hp⟩ := family_c11.mp h
    exact (uniform S a b M ha hb (escapes_of_limits hb hn) hM).1
      (fun u hu => (prior_c11 hM).mpr (hp u hu))
  rintro ⟨a,b,M,ha,hM,hb,hn,hp⟩
  exact (uniform S a b M ha hb (escapes_of_limits hb hn) hM).2
    (fun u hu => (prior_h52 hM).mpr (hp u hu))

#print axioms stability_and_block
end Helmholtz.Main
end
