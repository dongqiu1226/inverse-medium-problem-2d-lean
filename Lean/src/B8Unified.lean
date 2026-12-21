import B8General
import FinishStatements

noncomputable section
namespace Helmholtz.Simple.Diff.LowerAudit
open Helmholtz.Data Helmholtz.P1S5Flow
open Helmholtz.HourD (ClassicalFacts BesselNormalization CoreOptics)
open Helmholtz.HourD.B8Native (PoissonRegularity fixed_from_poisson)
open Helmholtz.Instability.P1HS.Cone.Source (ExteriorExpansion)
open Helmholtz.Interfaces (SimpleFamily)
open Helmholtz.Concentration.Shortening.Rounding.Coarse.Peano (linearPeano)
open Helmholtz.Concentration.Shortening.Rounding.Evolution (SurfaceTheorem SignedCollar)
open Helmholtz.Concentration.Shortening.Rounding.Trace (SmoothComposition)
open Helmholtz.Paper.WKB (TwoOrders)
open Helmholtz.Simple.Upper.Incoming.Boundary
open Helmholtz.Simple.Upper.Incoming (OpticalFormulas)
open Helmholtz.Nontrapping.ShellGain.Arc.Flat (MultiplicativeTrace disk_facts)
open Helmholtz.Simple.FiniteMorse.RealArc.GaussianB8 (fresnel_limit)
open Set MeasureTheory Filter
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4096

open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Main (SimpleStability)
open Helmholtz.Simple.Diff.Regularization (differentiableMedia physical_restrict BothCosts)
open Helmholtz.Concentration.BTwo.Ge.BVP (affine_disk_direct)

/-- The exact field needed by Helmholtz.Main.Paper, for any common
physical forward map on continuously differentiable media. -/
theorem simple_stability {H : Radial.Profile}
    (surface : SurfaceTheorem) (tube : SignedCollar) (composition : SmoothComposition)
    (c : ClassicalFacts H) (jn : BesselNormalization H)
    (p : PoissonRegularity) (ex : ExteriorExpansion) (h₂ : TwoOrders H)
    (hj : JacobiSignFormula) (hn : NormalVariationFormula) (hw : PolarJacobiFormula)
    (hl : SantaloIdentity) (htrace : MultiplicativeTrace)
    {F : Forward} (f : ForwardProblem differentiableMedia F) : SimpleStability F := by
  have hdisk := disk_facts c.poisson htrace
  let o : CoreOptics := ⟨linearPeano,surface,tube,composition⟩
  let fo : OpticalFormulas H :=
    ⟨⟨fresnel_limit,Upper.Defect.Shell.symbol_of_two_orders_b8 c.relations h₂,hdisk⟩,hj,hw,hl⟩
  have h := theorem_1_2 surface tube composition c jn p ex h₂ hj hn hw hl htrace
  intro l β hb hv hm
  constructor
  · intro S M hM hS hlim
    have ff := physical_restrict hv hm hS f
    obtain ⟨_,C,hC,est⟩ := h.1 l β M hb hv hm hM S hS hlim
    have eq (G : Forward) (g : ForwardProblem S G) : BothCosts S G ((l:ℝ)+β) C :=
      fun K hk a ha b hb' =>
        ⟨(est G g K hk a ha b hb').1,(est G g K hk a ha b hb').2.1⟩
    exact ⟨⟨C,hC,eq F ff⟩,fun K hk a ha b hb' => (est F ff K hk a ha b hb').2.2,
      C,hC,eq⟩
  obtain ⟨η,hη,sharp⟩ := h.2
  refine ⟨η,hη,?_⟩
  intro ε he hε
  have hs := (sharp l β ε hb hv hm he hε).1
  obtain ⟨U,B,_,hU,hu,hb',hd⟩ := Smoothing.smooth_small hs hb hv he hm
  have rates (G : Forward) (g : ForwardProblem (smallClass l β ε) G) :=
    Regularization.small_rates_smooth hb hv he hm hs o c jn h₂ fo hn g
      affine_disk_direct hU hu hd
      (fun ne => b8_measured_geometry hb hv hm o fo U ne hU
        (hu.trans small_regular) (max 1 B) (le_max_left _ _) (hb'.mono (le_max_right _ _)))
  have gg := rates F (physical_restrict hv hm small_regular f)
  exact ⟨hs.2,gg.1,gg.2,fun G g => (rates G g).2⟩

#print axioms simple_stability
end Helmholtz.Simple.Diff.LowerAudit
end
