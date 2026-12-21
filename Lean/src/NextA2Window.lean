import NextA2Physical
import NextA1Route

/-! Proposition 4.1, smoothness order 5/2. The energy and clock are
selected before taking the finite cover. The only family sampled by
the comparison is the actual signed smoothing of the two inputs. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc.Experiment
open Set MeasureTheory Filter Elliptic
open Helmholtz.Data (Medium Forward)
open Helmholtz.HourD (Operators Escapes OpticalFacts)
open Helmholtz.Acoustic (ForwardProblem)
open Helmholtz.Main (WindowConclusion)
open Helmholtz.Nontrapping.PhysicalPrior (Sobolev)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (plateau_exists)
open scoped Topology ContDiff

variable {S : Set Medium} {G U : Set Coeff} {l u L S₀ K k₀ d W : ℝ}
    {μ : Measure Plane} [IsProbabilityMeasure μ]
    {Y : Radial.Profile} {D : Operators} {F : Forward}
    {k K₀ α : ℝ}

variable (E : Experiment S G U μ Y D l u L S₀ K k₀ d)
include E

theorem bounds (v : Medium) (hv : v ∈ S) (x : Plane) :
    l ≤ v.n x ∧ v.n x ≤ u :=
  ⟨E.co.floor _ (E.co.incl hv) x,
    (le_abs_self _).trans ((E.co.first _ (E.co.incl hv)).bound x)⟩

theorem choose_route :
    ∃ (a b : ℝ) (χ : ℝ → ℝ) (t : ℝ) (M N : ℕ)
      (p : Plan S G μ l u 2 (Early.earlyTime l u) t (Early.requirement 2 t l u) χ M N),
      0 < a ∧ a < b ∧ p.Route D a b := by
  have hl := E.co.lower
  have hu := hl.trans_le E.co.upper
  obtain ⟨χ,hχ⟩ := band_light (half_pos hl) (show l/2 ≤ 2*u by linarith [E.co.upper])
  obtain ⟨ϑ,a,b,ha,hb,h₁,h₂,he⟩ := Early.energy_band hχ.profile
  obtain ⟨C,hC,grad⟩ := E.poisson
  obtain ⟨t,«ω»,hω,hleg⟩ := Early.choose_legs E.reference E.physics h₁ h₂ he
    E.finite E.escape E.size grad hC
  have ht := Early.early_pos hl hu
  obtain ⟨α,hα⟩ := Early.choose_split hω ht
  obtain ⟨mask₀,hLambda⟩ := plateau_exists (by norm_num : (0:ℝ)<7/4) (by norm_num : (7:ℝ)/4<2)
  have href := Early.references E.co E.geo (le_refl (2:ℝ)) ht t
  obtain ⟨M,N,⟨p⟩⟩ := plan E.co E.flight.unit hχ href
  refine ⟨a,b,χ,t,M,N,p,ha,hb,?_⟩
  exact Early.route p E.reference.calculus E.co ht le_rfl E.physics E.size (h₁.band hω)
    hα hLambda E.flight hleg

theorem sobolev_block (hw : 0 ≤ W) (hs : ∀ v ∈ S, Sobolev (5/2) W v) :
    RowCap S D 1 2 ∧ RawBlock S D := by
  obtain ⟨a,b,χ,t,M,N,p,ha,hb,hr⟩ := E.choose_route
  exact E.sobolev_route p ha hb hr hw hs

/-- The physical forward map and the scale of the data interval are
arbitrary. In particular k is independent of the threshold k₀ used
to invoke the high-frequency resolvent estimates. -/
theorem sobolev_window (hk : 0 < k) (hK : k < K₀) (hα : 0 < α) (hα' : α < 1)
    (hw : 0 ≤ W) (hs : ∀ v ∈ S, Sobolev (5/2) W v) (hn : Escapes S)
    (o : OpticalFacts) (hf : ForwardProblem S F) :
    WindowConclusion S F k K₀ α (5/2) (3/4) (3/2) := by
  obtain ⟨cap,block⟩ := E.sobolev_block hw hs
  obtain ⟨C,hC,grad⟩ := E.poisson
  exact raw_h52 hk hK hα hα' E.co.lower E.bounds hw hs hn o E.physics.classical hf
    grad hC E.physics.lower E.physics.radius E.physics.cuts E.flight.floor E.include_raw cap block

end Helmholtz.Nontrapping.ShellGain.Arc.Experiment
end
