import FinishACutoff

/-! Chapter 14 of [Z] applied to the bounded resolvent.
The support in the reciprocal variable is transported back to
physical energy only after the ellipticity bounds have been checked. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Profile Helmholtz.P1S4Evolution Helmholtz.P1S4Calculus
open Helmholtz.P1S4Exterior Helmholtz.P1S4Resolvent
open scoped ContDiff SchwartzMap
namespace Helmholtz.StaticConstruction.Standard.Fixed

variable {Q : Quantizer} {m : ℝ → Plane → ℝ} {a : Plane → ℝ}
  {h c C B : ℝ} {N : ℕ} {f : 𝓢(ℝ,ℂ)} {χ : ℝ → ℝ}

structure MetricAt (h c C B : ℝ) (N : ℕ) (a : Plane → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ a
  values : ∀ x, c ≤ a x ∧ a x ≤ C
  jets : ∀ j : ℕ, 1 ≤ j → j ≤ N → ∀ x,
    ‖iteratedFDeriv ℝ j (P1S4Local.zoom a 0 (unit h)) x‖ ≤ B

theorem MetricAt.realized (p : MetricAt h c C B N a) (hc : 0 < c) (hC : 0 < C) :
    IsResolvent a h (P1S4Resolvent.resolvent a h) ∧ IsSelfAdjoint (P1S4Resolvent.resolvent a h) := by
  obtain ⟨L⟩ := exists_model h hc hC p.smooth.continuous p.values
  rw [L.realizes]
  exact ⟨L.graph_iff,(star_eq_adjoint _).trans L.self_J⟩

theorem metric_at (e : Elliptic m) (N : ℕ) :
    ∃ c C B : ℝ, 0 < c ∧ 0 < C ∧ 0 < B ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), MetricAt h c C B N (m h) := by
  obtain ⟨c,C,hc,hC,hb⟩ := e.bounds
  obtain ⟨B,hB,hj⟩ := elliptic_jets e N
  refine ⟨c,C,B,hc,hC,hB,?_⟩
  filter_upwards [hb,hj] with h ht hn
  exact ⟨ht.1,ht.2,hn⟩

def spectralRegion (a : Plane → ℝ) (f : 𝓢(ℝ,ℂ)) :=
  {z | reciprocal a z ∈ tsupport (f : ℝ → ℂ)}

/-- Fixed Taylor order for a scalar function of (1+P)⁻¹. No small
factor is requested for derivatives of a. In particular the input
allows derivatives of the rescaled coefficient of order one. -/
def Functional (Q : Quantizer) :=
  ∀ (f : 𝓢(ℝ,ℂ)) (n N : ℕ), ∃ j : ℕ, ∀ c C B : ℝ, 0 < c → 0 < C → 0 < B →
    ∃ D > (0:ℝ), ∀ h, InRange h → ∀ a, MetricAt h c C B j a →
      ∀ J : Op, IsResolvent a h J → IsSelfAdjoint J →
      Approx Q h n N D (spectralRegion a f) (smooth J f)

theorem zero_time (hf : ∀ r : ℝ, f r = (χ (r⁻¹-1):ℂ)) (h : ℝ) (J : Op) :
    propagator J χ h 0 = smooth J f := by
  have he : time χ h 0 = fun z : ℂ => f z.re := by
    funext z
    simp [time,P1S4Calculus.energy,hf]
  rw [propagator,he,smooth]

theorem back_to_level (hf : ∀ r : ℝ, f r = (χ (r⁻¹-1):ℂ)) (hp : ∀ x, 0 < a x) :
    spectralRegion a f ⊆ {z | level a z ∈ tsupport χ} := by
  intro z hz
  have hm := hp z.1
  have hr : 0 < reciprocal a z := by unfold reciprocal; positivity
  have he : (reciprocal a z)⁻¹-1 = level a z := by
    unfold reciprocal level
    rw [inv_div]
    field_simp
    <;> ring
  by_contra hn
  change reciprocal a z ∈ tsupport (f : ℝ → ℂ) at hz
  refine (show reciprocal a z ∉ tsupport (f : ℝ → ℂ) from ?_) hz
  apply notMem_tsupport_iff_eventuallyEq.mpr
  have hc : ContinuousAt (fun u : ℝ => u⁻¹-1) (reciprocal a z) :=
    (continuousAt_id.inv₀ hr.ne').sub continuousAt_const
  have hu : (reciprocal a z)⁻¹-1 ∉ tsupport χ := by rw [he];exact hn
  filter_upwards [hc.eventually (notMem_tsupport_iff_eventuallyEq.mp hu)] with t ht
  change χ (t⁻¹-1) = 0 at ht
  change f t = 0
  rw [hf,ht,Complex.ofReal_zero]

theorem Functional.all (g : Composition Q) (p : Functional Q)
    (e : Elliptic m) (f : 𝓢(ℝ,ℂ)) :
    Expands Q (fun h X S => X = smooth (P1S4Resolvent.resolvent (m h) h) f ∧ S = univ) := by
  apply expands g
  intro n N
  obtain ⟨j,hj⟩ := p f n N
  obtain ⟨c,C,B,hc,hC,hB,he⟩ := metric_at e j
  obtain ⟨D,hD,hq⟩ := hj c C B hc hC hB
  refine ⟨D,hD,?_⟩
  filter_upwards [eventually_range,he] with h r hm X S hx
  obtain ⟨rfl,rfl⟩ := hx
  obtain ⟨_,a,ha,ht⟩ := hq h r _ hm _ (hm.realized hc hC).1 (hm.realized hc hC).2
  exact ⟨isClosed_univ,a,⟨ha.smooth,subset_univ _,ha.jets⟩,ht⟩

theorem Functional.localized (g : Composition Q) (p : Functional Q) (e : Elliptic m)
    (hc : Profile χ) :
    Expands Q (fun h X S => X = propagator (P1S4Resolvent.resolvent (m h) h) χ h 0 ∧
      S = {z | level (m h) z ∈ tsupport χ}) := by
  obtain ⟨u,hu⟩ := hc.schwartz
  apply expands g
  intro n N
  obtain ⟨j,hj⟩ := p u n N
  obtain ⟨c,C,B,hc,hC,hB,he⟩ := metric_at e j
  obtain ⟨D,hD,hq⟩ := hj c C B hc hC hB
  refine ⟨D,hD,?_⟩
  filter_upwards [eventually_range,he] with h r hm X S hx
  obtain ⟨rfl,rfl⟩ := hx
  have hp : ∀ x, 0 < m h x := fun x => hc.trans_le (hm.values x).1
  have hv : Continuous (level (m h)) := (continuous_snd.norm.pow 2).div
    (hm.smooth.continuous.comp continuous_fst) (fun z => (hp z.1).ne')
  obtain ⟨_,a,ha,ht⟩ := hq h r _ hm _ (hm.realized hc hC).1 (hm.realized hc hC).2
  rw [zero_time hu]
  exact ⟨(isClosed_tsupport χ).preimage hv,a,
    ⟨ha.smooth,ha.support.trans (back_to_level hu hp),ha.jets⟩,ht⟩

theorem algebra (g : Composition Q) (p : Left Q) (f : Functional Q) : Algebra Q where
  zero := fun _ hh => g.linear.zero hh
  one := unital g p
  chart := fun _ _ flip hk ha hl => chart g p hk ha hl flip
  cutoff := fun _ _ h => cutoffs g p h
  spectral := fun _ hm _ hc => f.localized g hm hc
  smoothSpectral := fun _ hm u => f.all g hm u
  adjoint := fun _ hx => g.adjoint hx
  product := fun _ _ hx hy => g.product hx hy

#print axioms algebra
end Helmholtz.StaticConstruction.Standard.Fixed
end
