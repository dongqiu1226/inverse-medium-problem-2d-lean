import NextA3Passage
import NextA2Window

/-! Proposition 4.1 for the C¹,¹ class. The common time window serves
the two angular traces, both comparison sources, and the long-branch
argument. The larger energy profile is chosen before the reference
centres, while the low-pass scale is chosen inside each centre. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc.Experiment
open Set MeasureTheory Filter Elliptic
open Helmholtz.Data (Medium Forward)
open Helmholtz.HourD (Operators Escapes OpticalFacts)
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Main (WindowConclusion)
open Helmholtz.Nontrapping.PhysicalPrior (C11)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (plateau_exists)
open Helmholtz.Concentration.Virial (Coefficient)
open scoped Topology ContDiff

variable {S : Set Medium} {G U : Set Coeff} {l u L S₀ K k₀ d W : ℝ}
    {μ : Measure Plane} [IsProbabilityMeasure μ]
    {Y : Radial.Profile} {D : Operators} {F : Forward}
    {k K₀ α : ℝ}

variable (E : Experiment S G U μ Y D l u L S₀ K k₀ d)
include E

set_option maxHeartbeats 1000000 in
theorem coefficient_block (hw : 0 ≤ W) (hs : ∀ v ∈ S, Coefficient v.n W) :
    RowCap S D 1 2 ∧ RawBlock S D := by
  have hl := E.co.lower
  have hu := hl.trans_le E.co.upper
  obtain ⟨χ,hχ⟩ := band_light (half_pos hl) (show l/2 ≤ 2*u by linarith [E.co.upper])
  obtain ⟨ψ,a,b,ha,hb,h₁,h₂,he⟩ := Early.energy_band hχ.profile
  obtain ⟨C,hC,grad⟩ := E.poisson
  obtain ⟨t,«ω»,ϑ,δ,hω,hϑ,hδ,hone,hleg⟩ := Early.choose_green E.reference E.physics h₁ h₂ he
    E.finite E.escape E.size grad hC
  have ht := Early.early_pos hl hu
  obtain ⟨α,hα⟩ := Early.choose_split hω ht
  obtain ⟨mask₀,hLambda⟩ := plateau_exists (by norm_num : (0:ℝ)<7/4) (by norm_num : (7:ℝ)/4<2)
  have href := Late.strong_references E.co E.geo ht t
  obtain ⟨M,N,⟨p⟩⟩ := plan E.co E.flight.unit hχ href
  have hband := E.band ha hb.le hw (lipschitz_prior E.flight.unit hs)
  have hroute := Late.passage p E.reference E.co ht le_rfl E.physics E.size (h₁.band hω)
    hϑ hδ hone hω hα hLambda E.flight hleg hs hband
  exact Late.collected p ha hb hroute hband

theorem c11_block (hw : 0 ≤ W) (hs : ∀ v ∈ S, C11 W v) :
    RowCap S D 1 2 ∧ RawBlock S D := by
  obtain ⟨R,hR,hr⟩ := c11_coefficients E.co.lower E.bounds hw hs
  exact E.coefficient_block hR.le hr

theorem c11_window (hk : 0 < k) (hK : k < K₀) (hα : 0 < α) (hα' : α < 1)
    (hw : 0 ≤ W) (hs : ∀ v ∈ S, C11 W v) (hn : Escapes S)
    (o : OpticalFacts) (hf : ForwardProblem S F) :
    WindowConclusion S F k K₀ α 2 (4/5) 2 := by
  obtain ⟨cap,block⟩ := E.c11_block hw hs
  obtain ⟨C,hC,grad⟩ := E.poisson
  exact raw_c11 hk hK hα hα' E.co.lower E.bounds hw hs hn o E.physics.classical hf
    grad hC E.physics.lower E.physics.radius E.physics.cuts E.flight.floor E.include_raw cap block

#print axioms c11_window
end Helmholtz.Nontrapping.ShellGain.Arc.Experiment
end
