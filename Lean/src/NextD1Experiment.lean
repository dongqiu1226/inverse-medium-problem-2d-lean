import NextA3Poisson
import NextA1Flat
import NextA2Embedding
import NextA1Classical
import HourBDivergence
import NextA2Convolution
import NextD1Smooth
import NextA2Physical

/-! §§2,4. Fix the observation disk and frequency floor once and use
the same resolvents in the band inequalities and the final comparison.
The auxiliary closed class contains the actual media as well. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc
open Set MeasureTheory Filter Elliptic
open scoped Topology ContDiff
open Helmholtz.Data (Medium)
open Helmholtz.HourD Helmholtz.HourD.Flight
open Helmholtz.Paper.Window (HankelProfile)
open Helmholtz.Paper.WKB (DivergenceRule)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.PhysicalPrior (C11 Sobolev)

structure Analytical (Y : Radial.Profile) : Prop where
  calculus : StaticConstruction.StaticFacts
  speed : Terminal.FiniteSpeed
  lap : FreeLAP Y
  spectral : PositiveSpectralTheorem
  asymptotic : ∃ F, HankelProfile 1 (Y 0) F

variable {S : Set Medium} {a b L S₀ k₀ M : ℝ} {μ : Measure Plane} [IsProbabilityMeasure μ]
  {k : ScalarField} {Y : Radial.Profile}

def HasExperiment (S : Set Medium) (μ : Measure Plane) (Y : Radial.Profile)
    (a b S₀ k₀ : ℝ) :=
  ∃ (U : Set Coeff) (D : Operators) (u L K : ℝ),
    Experiment S (limits S a b) U μ Y D a u L S₀ K k₀ (min a 1/2)

theorem experiment (o : OpticalFacts) (c : ClassicalFacts Y) (hj : BesselNormalization Y)
    (ac : Analytical Y) (hk : BaseKernel μ k) (ha : 0 < a)
    (hb : ∀ u ∈ S, ∀ x, a ≤ u.n x ∧ u.n x ≤ b) (he : Escapes S)
    (hs : 5 ≤ S₀) (hf : 0 < k₀) (pr : PriorClass S)
    (geo : ∀ m ∈ limits S a b, Dynamics m) : HasExperiment S μ Y a b S₀ k₀ := by
  have hh := all_exponents sobolev_embedding pr
  obtain ⟨J,hJ,h⟩ := hh (1/4) (by norm_num) (by norm_num)
  have hd := fun u hu => (h u hu).1.cd
  have hl := fun u hu => (h u hu).2
  have co := limits_cohort ha hb (zero_le_one.trans hJ) hd hl
  have esc := limits_escape hk.unit ha hb (zero_le_one.trans hJ) hd hl he
  have sf := smoothing hk.unit ha hb (zero_le_one.trans hJ) hd hl (fun m hm => (geo m hm).2)
  have hs' : 3/2 < S₀ := by linarith
  obtain ⟨U,δ,D,hδ,hi,hmem,hfloor,hcut,hall⟩ := smooth_cuts c hj ha hs' sf
  obtain ⟨K,hK⟩ := hall k₀ hf
  have flight : FlightData S (limits S a b) U μ (min a 1/2) :=
    ⟨hk.unit,co.contains,co.compact,⟨_,fun m hm => ⟨co.first m hm,co.exterior m hm⟩⟩,
     fun m hm => (geo m hm).1,o.peano,
     smoothing_path test_convolution hk ha (fun u hu x => (hb u hu x).1) hh,
     ⟨δ,hδ,hmem⟩,hfloor⟩
  exact ⟨U,D,_,J,K,co,geo,flight,hi,ac.calculus.reference,ac.speed,
    ⟨c,ac.lap,ac.spectral,Helmholtz.Simple.Upper.Defect.cartesian_divergence,ac.asymptotic,hcut,hK,by positivity,hs'⟩,
    hs,esc,poisson_gradient,flat_estimates c.poisson⟩

theorem experiment_sobolev (o : OpticalFacts) (c : ClassicalFacts Y)
    (hj : BesselNormalization Y) (ac : Analytical Y) (hk : BaseKernel μ k) (ha : 0 < a)
    (hb : ∀ u ∈ S, ∀ x, a ≤ u.n x ∧ u.n x ≤ b) (he : Escapes S)
    (hs : 5 ≤ S₀) (hf : 0 < k₀) (hM : 0 ≤ M) (hp : ∀ u ∈ S, Sobolev (5/2) M u) :
    HasExperiment S μ Y a b S₀ k₀ := by
  apply experiment o c hj ac hk ha hb he hs hf (prior_h52_class o hb hM hp)
  intro m hm
  apply limit_dynamics o ha he hm (M:=M)
  obtain ⟨hd,_,v,hv,ht⟩ := hm
  exact sobolev_limit hd.continuous (fun i x => (hb _ (hv i) x).2) ht (fun i => hp _ (hv i))

theorem experiment_c11 (o : OpticalFacts) (c : ClassicalFacts Y)
    (hj : BesselNormalization Y) (ac : Analytical Y) (hk : BaseKernel μ k) (ha : 0 < a)
    (hb : ∀ u ∈ S, ∀ x, a ≤ u.n x ∧ u.n x ≤ b) (he : Escapes S)
    (hs : 5 ≤ S₀) (hf : 0 < k₀) (hM : 0 ≤ M) (hp : ∀ u ∈ S, C11 M u) :
    HasExperiment S μ Y a b S₀ k₀ := by
  apply experiment o c hj ac hk ha hb he hs hf (prior_c11_class ha hb hM hp)
  intro m hm
  apply limit_dynamics o ha he hm (M:=M)
  obtain ⟨hd,_,v,hv,ht⟩ := hm
  exact (JetLip.limit hd (fun i => raw_lip hM (hp _ (hv i))) ht).metric

#print axioms experiment_sobolev
#print axioms experiment_c11
end Helmholtz.Nontrapping.ShellGain.Arc
end
