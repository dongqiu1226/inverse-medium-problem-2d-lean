import FinishADiskFamily
import FinishAPropagation
import FinishAMass
import FinishAAnalytical
import FinishARates

/-! Theorem 1.1. The experiment uses threshold one for its auxiliary
resolvent estimates. The measurement floor in the theorem remains
arbitrary. The same experiment supplies the high-frequency bound
for the full-frequency corollary and the window rates. -/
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
namespace Helmholtz.Main

variable {Y : Radial.Profile} {Q : Quantizer} {S : Set Medium} {F : Forward} {a b W : ℝ}

theorem theorem_1_1_physical (o : CoreOptics) (c : ClassicalFacts Y)
    (hj : BesselNormalization Y) (p : Fixed.Left Q) (z : Fixed.Composition Q)
    (f : Fixed.Functional Q) (t : Fixed.ScalarTaylor) (l : Fixed.Lower Q)
    (speed : Terminal.FiniteSpeed) (lap : FreeLAP Y) (spec : PositiveSpectralTheorem)
    (hankel : ∃ F, HankelProfile 1 (Y 0) F)
    (ha : 0 < a) (hb : ∀ m ∈ S, ∀ x, a ≤ m.n x ∧ m.n x ≤ b)
    (he : Escapes S) (hW : 0 ≤ W) (hf : ForwardProblem S F) :
    ((∀ m ∈ S, C11 W m) → PaperRates S F 2 (4/5) 2) ∧
    ((∀ m ∈ S, Sobolev (5/2) W m) → PaperRates S F (5/2) (3/4) (3/2)) := by
  have ac := analytical p z f t l speed lap spec hankel
  constructor
  · intro hp
    obtain ⟨_,_,_,_,_,E⟩ := Arc.experiment_c11 o.expand c hj ac Arc.seed_kernel ha hb he
      (by norm_num : (5:ℝ) ≤ 8) zero_lt_one hW hp
    obtain ⟨cap,raw⟩ := E.c11_block hW hp
    obtain ⟨C,hC,grad⟩ := E.poisson
    have geo := geometry_c11 o.expand ha hb hW hp he
    have rows := inputs c grad hC (prior_c11_class ha hb hW hp)
      E.physics.lower E.physics.radius E.physics.cuts E.flight.floor E.include_raw hf
      (fun _ _ hlo _ => any_band cap hlo _) raw
    obtain ⟨Z⟩ := from_rows c geo hf (s:=2) (P:=3*ballCost W) (by norm_num)
      (by unfold ballCost; positivity) (fun _ hu _ hv => prior_c11 hW (hp _ hu) (hp _ hv)) rows
    refine paper_rates c hf geo
      (by norm_num) (by norm_num) ?_ Z ?_
    · exact fun _ hk => Rows.bounded c E.physics.lower E.physics.cuts E.flight.floor
        E.include_raw hf cap hk
    · apply rates_of_windows (by norm_num) (by norm_num) (by norm_num)
      intro k K₀ α hk hK hα hu
      exact physical_c11 hk hK hα hu hW hp c geo hf Z
  · intro hp
    obtain ⟨_,_,_,_,_,E⟩ := Arc.experiment_sobolev o.expand c hj ac Arc.seed_kernel ha hb he
      (by norm_num : (5:ℝ) ≤ 8) zero_lt_one hW hp
    obtain ⟨cap,raw⟩ := E.sobolev_block hW hp
    obtain ⟨C,hC,grad⟩ := E.poisson
    have geo := geometry_h52 o.expand ha hb hW hp he
    have rows := inputs c grad hC (prior_h52_class o.expand hb hW hp)
      E.physics.lower E.physics.radius E.physics.cuts E.flight.floor E.include_raw hf
      (fun _ _ hlo _ => any_band cap hlo _) raw
    obtain ⟨Z⟩ := from_rows c geo hf (s:=5/2) (P:=2*W) (by norm_num)
      (by positivity) (fun _ hu _ hv => prior_pair (hp _ hu) (hp _ hv)) rows
    refine paper_rates c hf geo
      (by norm_num) (by norm_num) ?_ Z ?_
    · exact fun _ hk => Rows.bounded c E.physics.lower E.physics.cuts E.flight.floor
        E.include_raw hf cap hk
    · apply rates_of_windows (by norm_num) (by norm_num) (by norm_num)
      intro k K₀ α hk hK hα hu
      exact physical_h52 hk hK hα hu hW hp c geo hf Z

#print axioms theorem_1_1_physical
end Helmholtz.Main
end
