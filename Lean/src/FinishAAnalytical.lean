import FinishAGarding
import NextD1Experiment

/-! Shared analytic entry for the two nontrapping estimates. The
spectral law, the outgoing kernel and the outgoing inverse use the
same Hankel convention as the measured data. -/
noncomputable section
open Helmholtz.StaticConstruction.Standard
open Helmholtz.Nontrapping.ShellGain
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Paper.Window (HankelProfile)
namespace Helmholtz.Main

theorem analytical {Y : Radial.Profile} {Q : Quantizer}
    (p : Fixed.Left Q) (z : Fixed.Composition Q) (f : Fixed.Functional Q)
    (t : Fixed.ScalarTaylor) (l : Fixed.Lower Q)
    (speed : Terminal.FiniteSpeed) (lap : FreeLAP Y)
    (spec : PositiveSpectralTheorem) (hankel : ∃ F, HankelProfile 1 (Y 0) F) :
    Arc.Analytical Y :=
  ⟨Fixed.rules p z f t l,speed,lap,spec,hankel⟩

#print axioms analytical
end Helmholtz.Main
end
