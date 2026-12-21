import FinishStatements
import FamilyBlock41
import PeanoGlobal
import MainIncident
import B8Normalization

/-! Direct route from the measured spectral rows to Proposition 4.1.
The low-frequency estimates, analytic continuation, stability rates and
the optimality and critical constructions are not used in the proof.
ScalarTaylor is the finite coefficient input still to be discharged. -/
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
namespace Helmholtz.Main.Block41.Rows41
set_option maxHeartbeats 3500000

variable {M a b : ℝ} {u v : Medium} {S : Set Medium} {F : Forward}

def RealC11 (M : ℝ) (u : Medium) :=
  (∀ x, |u.n x - 1| ≤ M) ∧ ContDiff ℝ 1 u.n ∧
    ∀ x y, ‖fderiv ℝ u.n x - fderiv ℝ u.n y‖ ≤ M*‖x-y‖

theorem convert_c11 (hM : 0 ≤ M) : Nontrapping.PhysicalPrior.C11 M u ↔ RealC11 M u := by
  constructor
  · intro h
    refine ⟨?_,raw_lip hM h⟩
    intro x
    simpa only [carrier,Complex.ofRealCLM_apply,Complex.norm_real,Real.norm_eq_abs]
      using h.1 x
  rintro ⟨hv,hd,hl⟩
  have der (x : Plane) : HasFDerivAt (carrier u)
      (Complex.ofRealCLM.comp (fderiv ℝ u.n x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x
      ((hd.differentiable one_ne_zero x).hasFDerivAt.sub_const 1)
  refine ⟨fun x => ?_,fun x => (der x).differentiableAt,?_⟩
  · simpa only [carrier,Complex.ofRealCLM_apply,Complex.norm_real,Real.norm_eq_abs]
      using hv x
  intro x y
  rw [(der y).fderiv,(der x).fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM (norm_nonneg _))
  intro z
  have h := ((fderiv ℝ u.n y - fderiv ℝ u.n x).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right (hl y x) (norm_nonneg _))
  simpa only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,← map_sub,
    Complex.ofRealCLM_apply,← Complex.ofReal_sub,Complex.norm_real] using h

/-- Sum of the three global bounds in the full Hölder norm. -/
def FullC11 (M : ℝ) (u : Medium) :=
  ContDiff ℝ 1 u.n ∧ ∃ A B D : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ D ∧ A+B+D ≤ M ∧
    (∀ x, |u.n x-1| ≤ A) ∧ (∀ x, ‖fderiv ℝ u.n x‖ ≤ B) ∧
    ∀ x y, ‖fderiv ℝ u.n x - fderiv ℝ u.n y‖ ≤ D*‖x-y‖

theorem FullC11.to_prior (h : FullC11 M u) : RealC11 M u := by
  obtain ⟨hd,A,B,D,ha,hb,hd',hm,hf,hg,hl⟩ := h
  exact ⟨fun x => (hf x).trans (by linarith),hd,fun x y =>
    (hl x y).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))⟩


def PlaneH52 (M : ℝ) (u : Medium) :=
  let E := powerEnergy (5/2) (lifted (contrast u.n))
  Integrable E ∧ Real.sqrt (∫ ξ, E ξ) ≤ M

theorem prior_h52 (hM : 0 ≤ M) : Sobolev (5/2) M u ↔ PlaneH52 M u := by
  have he : lifted (contrast u.n) = Direct.Comparison.contrast u.n vacuum.n := by
    funext x
    simp [lifted,contrast,Direct.Comparison.contrast,vacuum]
  dsimp only [PlaneH52,Sobolev]
  rw [he,prior_transfer,prior_integral,Real.sqrt_le_iff,and_iff_right hM]



theorem family_escapes (hb : ∀ u ∈ S, ∀ x, a ≤ u.n x ∧ u.n x ≤ b)
    (hn : ∀ m ∈ limits S a b, Nontrapping m) : Escapes S := by
  rintro m hd ⟨v,hv,ht⟩
  apply hn
  refine ⟨hd,?_,v,hv,ht⟩
  intro x
  exact ⟨ge_of_tendsto (limit_value ht x) (Eventually.of_forall fun i => (hb _ (hv i) x).1),
    le_of_tendsto (limit_value ht x) (Eventually.of_forall fun i => (hb _ (hv i) x).2)⟩

theorem direct {Y : Radial.Profile} {Q : Quantizer}
    (shortening : SurfaceTheorem) (tube : SignedCollar) (composition : SmoothComposition)
    (c : ClassicalFacts Y) (p : Fixed.Left Q) (z : Fixed.Composition Q)
    (f : Fixed.Functional Q) (t : Fixed.ScalarTaylor) (l : Fixed.Lower Q)
    (speed : Terminal.FiniteSpeed) (lap : FreeLAP Y) (spec : PositiveSpectralTheorem)
    (hankel : ∃ V, HankelProfile 1 (Y 0) V) (poisson : B8.PoissonRegularity) :
    Proposition41 := by
  have o : CoreOptics := ⟨Peano.linearPeano,shortening,tube,composition⟩
  have hj := Helmholtz.Instability.P1HS.Cone.Source.BesselFlux.normalization c
  obtain ⟨F,hF,_⟩ := one_map (B8.fixed_from_poisson c poisson)
    (Helmholtz.Instability.P1HS.Cone.Source.exterior_proved c) c
  have ac := analytical p z f t l speed lap spec hankel
  intro S prior ℓ cut
  have build : Geometry S ∧ Nonempty (RadialBlocks S F) := by
    rcases prior with ⟨a,b,W,ha,hW,hb,hn,h⟩ | ⟨a,b,W,ha,hW,hb,hn,h⟩
    · have he := family_escapes hb hn
      have hp : ∀ u ∈ S, Nontrapping.PhysicalPrior.C11 W u :=
        fun u hu => (convert_c11 hW).mpr (FullC11.to_prior (h u hu))
      have hf := forward_of_geometry hF (geometry_c11 o.expand ha hb hW hp he)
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
      exact ⟨geo,⟨Z⟩⟩
    · have he := family_escapes hb hn
      have hp : ∀ u ∈ S, Sobolev (5/2) W u := fun u hu => (prior_h52 hW).mpr (h u hu)
      have hf := forward_of_geometry hF (geometry_h52 o.expand ha hb hW hp he)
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
      exact ⟨geo,⟨Z⟩⟩
  obtain ⟨geo,⟨Z⟩⟩ := build
  have fwd := forward_of_geometry hF geo
  obtain ⟨_,_,_,_,_,reg,_⟩ := geo
  refine independent fwd (fun m hm _ hk _ _ _ => fixed_unique c
    (a := m) (reg m hm).1 hk) ?_
  let φ := fun z : Data.Plane => ℓ ‖z‖
  have ann : Annular φ := by
    intro z hz
    obtain ⟨h₁,h₂⟩ := cut.2.1 (subset_tsupport φ (show z ∈ Function.support φ from hz))
    exact ⟨h₁.le,h₂.le⟩
  have compact : HasCompactSupport φ := by
    apply HasCompactSupport.intro (isCompact_closedBall (0:Data.Plane) 4)
    intro z hz
    apply image_eq_zero_of_notMem_tsupport
    intro ht
    exact hz (by simpa using (cut.2.1 ht).2.le)
  obtain ⟨T,a,b,C,d,L,sym,ha,hb,hC,hd,hL,H⟩ :=
    general Z cut.1.continuous compact ann
  refine ⟨T,a,b,C,d,L,sym,ha,hb,hC,hd,hL,?_⟩
  intro u hu v hv h hh hs
  have cont : ContinuousOn (mismatch F u v) (Icc (a/h) (b/h)) :=
    ((forward_continuous c fwd hu (reg u hu).1).sub
      (forward_continuous c fwd hv (reg v hv).1)).norm.mono
        (fun _ hx => (div_pos ha hh).trans_le hx.1)
  exact ⟨(cont.pow 2).integrableOn_compact isCompact_Icc,H u hu v hv h hh hs⟩

#print axioms direct
end Helmholtz.Main.Block41.Rows41
end
