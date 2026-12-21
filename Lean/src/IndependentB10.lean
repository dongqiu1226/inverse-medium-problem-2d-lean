import AlignedB9
import SharpTransfer

/-! Standalone Section 5. No assumptions on the Section 4 quantizer,
the spherical model, propagation, a stability inequality or a lower pair. -/
noncomputable section
namespace Helmholtz.Instability.P1HS.Cone
open Set Helmholtz.Data Helmholtz.HourD
open Helmholtz.Simple.Diff.Regularization
open Helmholtz.Simple.Diff.LowerAudit
open Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Concentration.Shortening.Rounding.Evolution (SurfaceTheorem SignedCollar)
open Helmholtz.Concentration.Shortening.Rounding.Trace (SmoothComposition)
open Helmholtz.Paper.Window (HankelProfile)
open Helmholtz.Nontrapping.ShellGain.Arc.Flat (MultiplicativeTrace)
open Helmholtz.Main
set_option maxHeartbeats 5200000
set_option synthInstance.maxSize 4096

theorem section_five_independent {H : Radial.Profile}
    (shortening : SurfaceTheorem) (tube : SignedCollar) (composition : SmoothComposition)
    (c : ClassicalFacts H) (hankel : ∃ V, HankelProfile 1 (H 0) V)
    (poisson : HourD.B8.PoissonRegularity)
    (expvol : ExpB8.ExponentialVolume) (fixedJacobi : VariationB8.FixedTimeJacobi)
    (direct : SantaloB8.DirectSantalo) (trace : MultiplicativeTrace) :
    ∃ F : Forward, Acoustic.ForwardProblem differentiableMedia F ∧
      (∀ T ⊆ differentiableMedia, ∀ G : Forward, Acoustic.ForwardProblem T G → Agrees T F G) ∧
      AlignedApproximation F c hankel ∧ SimpleStability F ∧ SharpPrior F := by
  obtain ⟨F,hF,unique⟩ := one_map (Helmholtz.HourD.B8.fixed_from_poisson c poisson)
    (Source.exterior_proved c) c
  have hj := jacobi_sign_of_criterion (ExpB8.criterion expvol)
  have hw := PolarB8.from_local_jacobian (ExpB8.local_jacobian expvol) hj
  have hl := MeasureB8.santalo_identity (SantaloB8.recover_chart direct)
  have hn := VariationB8.normal_variation fixedJacobi
  let o : CoreOptics := ⟨Peano.linearPeano,shortening,tube,composition⟩
  have common : CommonApproximation F c hankel := by
    intro S l β M hne hs hb hv hM hm hr
    obtain ⟨U,A,hA,hU,hu,hbnd,approx⟩ :=
      Helmholtz.Simple.Diff.Smoothing.smooth_family_exact
        (Helmholtz.Simple.Diff.Smoothing.simple_open Peano.linearPeano) hs hb hv hM hm hr
    have ne : U.Nonempty := by
      obtain ⟨n,hn'⟩ := hne
      obtain ⟨u,hu',_⟩ := approx n hn'
      exact ⟨u 0,hu' 0⟩
    obtain ⟨γ,d⟩ := collar_exists hU ne
    have fU := physical_restrict hv hm hu hF
    obtain ⟨real,s,q,C,B,hq,hC,hB,remainders,rigidity,valid⟩ :=
      survey_with_remainders d ne hbnd hj hw hl hn c shortening tube composition
        hankel trace hu hb hv hm
    exact ⟨U,A,hU,γ,d,hA,hu,hbnd,approx,fU,real,s,q,C,B,hq,hC,hB,remainders,rigidity,valid F fU⟩
  have aligned := common.arc_and_hs.aligned hF o expvol fixedJacobi direct trace
  refine ⟨F,hF,unique,aligned,?_⟩
  apply sharp_from_upper c (fun j β hb hv hm => aligned.mixed.upper unique j β hb hv hm)
  obtain ⟨η,hη,lower⟩ := lower_physics c poisson hankel hj hn hw hl trace
  refine ⟨η,hη,?_⟩
  intro j β ε hb hv hm he hε
  obtain ⟨hs,_,rates⟩ := lower j β ε hb hv hm he hε
  exact ⟨hs,physical_restrict hv hm Helmholtz.Simple.Diff.small_regular hF,rates⟩

#print axioms section_five_independent
end Helmholtz.Instability.P1HS.Cone
end
