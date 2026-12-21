import FinishDLongChoice
import NextD1Stability

/-! main.tex, Lemma 4.8. Choose the common data first, then take
the uniform estimate on all near-diagonal pairs. The exponent k is
arbitrary. Neither the exact short kernel nor the Gram operator
depends on k or on an auxiliary broad input symbol. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc
open Set MeasureTheory Filter
open scoped Topology ContDiff
open Helmholtz.Data (Medium)
open Helmholtz.HourD (Operators CoreOptics ClassicalFacts BesselNormalization Escapes limits)
open Helmholtz.HourD.Flight (regularized)
open Helmholtz.Nontrapping.PhysicalPrior (C11 Sobolev)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.ShortSymbol (Symbol)

variable {S : Set Medium} {G U : Set Coeff} {c u L a b S₀ K k₀ d W : ℝ}
    {μ : Measure Plane} [IsProbabilityMeasure μ]
    {Y : Radial.Profile} {D : Operators}

set_option maxHeartbeats 2000000 in
theorem Experiment.lemma_4_8 (E : Experiment S G U μ Y D c u L S₀ K k₀ d) :
    LongFamily S G μ D c u S₀ := by
  have hc := E.co.lower
  have hu := hc.trans_le E.co.upper
  obtain ⟨χ,hχ,hbright⟩ := bright_cut (half_pos hc) (show c/2 ≤ 2*u by linarith [E.co.upper])
  obtain ⟨ψ,a,b,ha,hb,h₁,h₂,he⟩ := Early.energy_band hχ.profile
  obtain ⟨T,«ω»,hω,hx,hy⟩ := TimeGap.shared_clock E.reference E.physics.spectral
    E.finite E.escape E.physics.radius h₁ h₂
  have hT : 0 < T := by
    by_contra! hz
    have hzero := hω.stop 0 (by simpa using hz)
    exact zero_ne_one (hzero.symm.trans hω.unit)
  have ht := Early.early_pos hc hu
  obtain ⟨α,hα,hα',h₀,hstop⟩ := smooth_split hω ht
  obtain ⟨l,hl⟩ := plateau_exists (by norm_num : (0:ℝ)<21/16) (by norm_num : (21:ℝ)/16<23/16)
  have href := Late.strong_references E.co E.geo ht T
  obtain ⟨M,N,⟨p⟩⟩ := plan E.co E.flight.unit hχ href
  obtain ⟨γ,hγ,hgap⟩ := common_small p.gap (fun j => (p.z.item j).win.gap)
  obtain ⟨R,hR,grad⟩ := E.poisson
  have legs : ∀ {m : ℝ → Plane → ℝ}, Causal.MediumAt U (regularized μ G) m d →
      ∃ B : Symbol, Late.SpectralLeg D m χ «ω» l B S₀ a b T := by
    intro m hm
    exact Late.spectral_leg E.reference E.physics (h₁.band hω) (h₂.band hω) he hx hy
      hm E.size grad hR hl
  obtain ⟨C,hC,hs⟩ := Late.spectral_uniform p E.reference E.co ht le_rfl E.physics
    E.size (h₁.band hω) hα hl hgap E.flight legs
  refine ⟨χ,«ω»,α,l,a,b,T,Early.earlyTime c u,γ,C,M,N,p,
    hχ,hbright,ha,hb,hT,⟨h₁.band hω⟩,ht,hα,hα',h₀,hstop,hl,paper_mask hl,
    p.cover,p.cover.positive_sum,
    fun q x hx => (p.cover.inside q x hx).trans_lt (by norm_num),
    p.index.near,hγ,hgap,fun j => (p.z.item j).positive,
    p.pad.smooth,p.pad.compact,annulus_origin p.r_pos p.pad,p.pad,p.input,hC,
    Late.ordered_family p hγ hs,?_⟩
  intro k
  filter_upwards [hs k,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds p.index.scale)] with h hg hh ht' i
  have hle := (show h < p.h₀ from ht').le
  have hnear := p.index.nearby i h hh hle
  exact ⟨hnear.1,hnear.2,(p.index.pair i h hh hle).1.toValues,hg i⟩

theorem lemma_4_8 (o : CoreOptics) (c : ClassicalFacts Y) (hj : BesselNormalization Y)
    (ac : Analytical Y) (ha : 0 < a)
    (hb : ∀ n ∈ S, ∀ x, a ≤ n.n x ∧ n.n x ≤ b)
    (he : Escapes S) (hW : 0 ≤ W)
    (hs : (∀ n ∈ S, C11 W n) ∨ (∀ n ∈ S, Sobolev (5/2) W n)) :
    ∃ (D : Operators) (u : ℝ) (U : Set Coeff) (L K : ℝ),
      Experiment S (limits S a b) U stencilLaw Y D a u L 8 K 1 (min a 1/2) ∧
      LongFamily S (limits S a b) stencilLaw D a u 8 := by
  rcases hs with hs|hs
  · obtain ⟨U,D,u,L,K,E⟩ := experiment_c11 o.expand c hj ac seed_kernel ha hb he
      (by norm_num : (5:ℝ) ≤ 8) zero_lt_one hW hs
    exact ⟨D,u,U,L,K,E,E.lemma_4_8⟩
  obtain ⟨U,D,u,L,K,E⟩ := experiment_sobolev o.expand c hj ac seed_kernel ha hb he
    (by norm_num : (5:ℝ) ≤ 8) zero_lt_one hW hs
  exact ⟨D,u,U,L,K,E,E.lemma_4_8⟩

#print axioms Experiment.lemma_4_8
#print axioms lemma_4_8
end Helmholtz.Nontrapping.ShellGain.Arc
end
