import HourCStaticUniform

noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Principal Helmholtz.P1S4TubeOps Helmholtz.P1S4Propagate
open Helmholtz.P1S4Global Helmholtz.P1S4Selection Helmholtz.P1S4Resolvent
open Helmholtz.P1S4Calculus Helmholtz.P1S4Mean Helmholtz.P1S4Test
open Helmholtz.P1S4Profile Helmholtz.P1S4Exterior
open scoped InnerProduct ContDiff
namespace Helmholtz.StaticConstruction

variable {m : ℝ → Plane → ℝ} {a : Plane → ℝ} {σ : ℕ → ℝ} {K : Set Pair}
    {u w : Kernel} {B D : ℝ → Op} {χ : ℝ → ℝ} {p : Program χ}
    {T ε d b R h E t s v : ℝ} {N i : ℕ} {U : Set ℝ}


/-!
Application of ordinary sharp Gårding. The number of symbol
seminorms in that theorem need not be specified. Every one of them
is bounded after the spatial dilation, uniformly over all relevant
parameters and both signs. No positivity of an operator-valued
derivative is postulated.
-/
def PhaseBound (N : ℕ) (C h : ℝ) (f : Pair → ℝ) :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    ∀ j ≤ N, ∀ z, ‖iteratedFDeriv ℝ j (f ∘ scalePhase h) z‖ ≤ C

/-- Sharp Gårding [Z, Chapter 4] in the variables (X,ξ) with
parameter μ = h^(1-ρ). Its quadratic form is transported by unitary
spatial dilation. The upper-bound convention uses the negative
of the usual nonnegative symbol. -/
def Sharp : Prop :=
  ∃ J : ℕ, ∀ B : ℝ, 0 < B → ∀ᶠ C : ℝ in atTop, ∀ᶠ h in 𝓝[>] (0:ℝ),
    ∀ f : Pair → ℝ, PhaseBound J B h f → (∀ z, f z ≤ 0) →
      ∀ u, form (action h f) u ≤ C*P1S4Moving.gap h*‖u‖^2

set_option maxHeartbeats 1600000 in
theorem phase_bound (hm : UniformMetric m) (A : Family) (p : Program χ) (N : ℕ) :
    ∃ B > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ τ : Tag,
      A.Region τ.1.1 τ.1.2 → |τ.2| ≤ 1 → PhaseBound N B h (weight A p (m h) τ) := by
  obtain ⟨R,hR⟩ := A.uniform_near
  obtain ⟨D,hD,hj⟩ := metric_jets hm N
  obtain ⟨c,b,hc,_,hb⟩ := hm.bounds
  obtain ⟨B,hB,hk⟩ := P1S4Budget.uniform_outer zone_open (compactZone_isCompact A R c b D)
    (compactZone_subset hc) (amplitude_smooth A p) N
  have hB' := zero_lt_one.trans_le hB
  have hD' := zero_lt_one.trans_le hD
  refine ⟨N.factorial * B * D^N,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,unit_small (C:=1),hj,hb] with h hh hu hd hs τ hθ hr
  have hh' : 0 < h := hh
  rw [one_mul] at hu
  have hp (x) := hc.trans_le (hs.2 x).1
  have hlim := weight_limited A p hs.1 hp τ (hR _ _ hθ)
  refine ⟨hlim.smooth,hlim.pure.compact,?_⟩
  rw [weight_factor]
  apply bounded_on_support hD hB (amplitude_smooth A p) (assemble_jets hD hh' hu hd.1 τ) hk
  · exact fun z _ => hp (unit h • z.1)
  intro z hz
  rw [← weight_factor] at hz
  exact assemble_mem hθ hr hs.2 hd.2 (support_scaled hlim hz)

def UpperEstimate (A : Family) (p : Program χ) (m : ℝ → Plane → ℝ) (C h : ℝ) :=
  ∀ θ s, A.Region θ s → ∀ r : ℝ, |r| ≤ 1 →
    let f := weight A p (m h) ((θ,s),r)
    (∀ z, f z ≤ 0) → ∀ u, form (action h f) u ≤ C*P1S4Moving.gap h*‖u‖^2

theorem Sharp.upper (law : Sharp) (hm : UniformMetric m) (A : Family) (p : Program χ) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ h in 𝓝[>] (0:ℝ), UpperEstimate A p m C h := by
  obtain ⟨J,hJ⟩ := law
  obtain ⟨B,hB,hk⟩ := phase_bound hm A p J
  filter_upwards [hJ B hB] with C he
  filter_upwards [he,hk] with h hh hu θ s hθ r hr
  exact hh _ (hu ((θ,s),r) hθ hr)

#print axioms phase_bound
#print axioms Sharp.upper
end Helmholtz.StaticConstruction
end
