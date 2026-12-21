import WFB3FinishRates
import TerminalLower
import B8Fresnel
import TraceMain
import FinishB2Ready
import FinishB3Ready
import FinishB3Observation
import FinishB3Axis
import FinishB4Small

/-! §5. One collar is fixed on the whole compact closure. The same
survey is used for the travel-time bound, the stationary phase expansion
and the variable ray transform. Its last two scalar parameters affect
neither the travel-time function nor the outgoing axis. -/
noncomputable section
namespace Helmholtz.Simple.Upper.Incoming.Boundary
open Set
open Helmholtz.Data (Medium)
open Helmholtz.Interfaces
open Helmholtz.HourD (CoreOptics)
open Helmholtz.Simple.Diff.Smoothing (SmoothBound simple_open)
open Helmholtz.Simple.PhaseLift
open HalfOrder.Variation (AxisJets frames_of_axis)
set_option maxHeartbeats 5200000
set_option synthInstance.maxSize 4096

variable {S : Set Medium} {hs : SimpleFamily S}
  {γ B ε β : ℝ} {l : ℕ} {H : Radial.Profile}

theorem Collar.b8_measured (d : Collar hs γ) (hne : S.Nonempty)
    (hb : 0 < β) (hv : β ≤ 1) (hm : 5 ≤ (l:ℝ)+β)
    (hS : S ⊆ Diff.regular l β ε) (hf : SmoothBound S B)
    (o : CoreOptics) (fo : OpticalFormulas H) :
    Nonempty (RawGeometry S ((l:ℝ)+β)) := by
  have hop := simple_open o.peano
  have jets := d.jets hne
  have launch := d.launch hop fo.santalo
  have p := d.polar fo.sign jets
  have bounds := Uniform.reference_bounds d hne hf
  obtain ⟨obs,ht,hreg,htop⟩ := Uniform.reference_times d hne hf hS hb hv hm
  refine JetBounds.raw d bounds jets launch obs ht hreg htop ?_
  intro c L hc
  let s := instrument γ c L d.pos hc
  have aligned : Aligned s (1+3*γ) :=
    ⟨by change 1+γ < 1+3*γ; linarith [d.pos],rfl,rfl,rfl⟩
  have ax : AxisJets s S := Uniform.axis_four hs hne p.simple hf
    (zero_lt_one.trans (s.hd.trans s.hb)) s.hb aligned.radius
  exact frames_of_axis hop p hne aligned ax

theorem b8_measured_geometry (hb : 0 < β) (hv : β ≤ 1) (hm : 5 ≤ (l:ℝ)+β)
    (o : CoreOptics) (fo : OpticalFormulas H)
    (S : Set Medium) (hne : S.Nonempty) (hs : SimpleFamily S)
    (hS : S ⊆ Diff.regular l β ε) (B : ℝ) (_hB : 1 ≤ B) (hf : SmoothBound S B) :
    Nonempty (RawGeometry S ((l:ℝ)+β)) := by
  obtain ⟨γ,d⟩ := collar_exists hs hne
  exact d.b8_measured hne hb hv hm hS hf o fo

#print axioms b8_measured_geometry
end Helmholtz.Simple.Upper.Incoming.Boundary
end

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

/-- All of Theorem 1.2, including the two-sided moduli for arbitrary
nonempty subsets in the exponential window, and for the maximum and
arithmetic mean throughout the full tolerance range. -/
theorem theorem_1_2 {H : Radial.Profile}
    (surface : SurfaceTheorem) (tube : SignedCollar) (composition : SmoothComposition)
    (c : ClassicalFacts H) (jn : BesselNormalization H)
    (p : PoissonRegularity) (ex : ExteriorExpansion) (h₂ : TwoOrders H)
    (hj : JacobiSignFormula) (hn : NormalVariationFormula) (hw : PolarJacobiFormula)
    (hl : SantaloIdentity) (htrace : MultiplicativeTrace) : Theorem12 := by
  have hdisk := disk_facts c.poisson htrace
  let o : CoreOptics := ⟨linearPeano,surface,tube,composition⟩
  let fo : OpticalFormulas H :=
    ⟨⟨fresnel_limit,Upper.Defect.Shell.symbol_of_two_orders_b8 c.relations h₂,hdisk⟩,hj,hw,hl⟩
  have fixed := fixed_from_poisson c p
  obtain ⟨F,f,unique⟩ := Regularization.one_map fixed ex c
  refine assemble c f unique ?_ (theorem_1_2_lower c p ex h₂ hj hn hw hl hdisk)
  intro l β M hb hv hm hM S hr hs hf
  exact Regularization.upper hb hv hM hm hr hs o c jn h₂ fo hn hf fixed ex
    (Smoothing.simple_open linearPeano) (b8_measured_geometry hb hv hm o fo)

/-- The constant is fixed once S and m are fixed. In particular M is
only an existential witness and does not index the conclusion. -/
theorem upper_for_fixed_class (h : Theorem12)
    {S : Set Medium} {m : ℝ} (hm : 5 ≤ m) (hs : SimpleClosure S)
    (hr : ∃ (l : ℕ) (β M : ℝ), 0 < β ∧ β ≤ 1 ∧ (l:ℝ)+β = m ∧
      0 ≤ M ∧ S ⊆ regular l β M) :
    (∃ F : Forward, Acoustic.ForwardProblem S F) ∧ UniformRates S m := by
  obtain ⟨l,β,M,hb,hv,rfl,hM,hr⟩ := hr
  exact h.1 l β M hb hv hm hM S hr hs

/-- Both the integer differentiability order and the Hölder exponent
are determined by m, also when m is an integer. -/
theorem exponent_unique {l r : ℕ} {β α : ℝ}
    (hb : 0 < β) (hv : β ≤ 1) (ha : 0 < α) (hw : α ≤ 1)
    (hm : (l:ℝ)+β = (r:ℝ)+α) : l = r ∧ β = α := by
  have hl : l < r+1 := by exact_mod_cast (by linarith : (l:ℝ) < (r:ℝ)+1)
  have ht : r < l+1 := by exact_mod_cast (by linarith : (r:ℝ) < (l:ℝ)+1)
  have heq : l = r := by omega
  subst r
  exact ⟨rfl,by linarith⟩

#print axioms upper_for_fixed_class
#print axioms exponent_unique

#print axioms theorem_1_2
#print Theorem12
#print SimpleClosure
#print UniformRates
#print OptimalRates
#print TwoSided
end Helmholtz.Simple.Diff.LowerAudit
end

