import WFB3FinishOptimal
import FinishB4Family
import HourSource

/-! Construction of a positive-frequency forward map for a new
smoothing class. Classical existence is used only at one medium,
one incident direction and one frequency. The L² representative and
continuity in both angles are obtained before choosing the map. -/
noncomputable section
namespace Helmholtz.Simple.Diff.Regularization
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Helmholtz.Data Helmholtz.Acoustic Helmholtz.HourD
open Helmholtz.P1S5Flow.Perturb (pairE_integrable)
open Helmholtz.Instability.P1HS.Cone.Source (ExteriorExpansion)
open Helmholtz.Direct.Comparison (scattered_exterior)
open Smoothing (SmoothBound Approx)
set_option maxHeartbeats 1900000

/-- Colton–Kress [CK], direct scattering by a C¹ compactly
supported contrast. Positivity and the exterior value are fields of
Medium. No continuity in n or uniform resolvent estimate is requested. -/
def FixedIncident : Prop :=
  ∀ a : Medium, ContDiff ℝ 1 a.n → ∀ k : ℝ, 0 < k → ∀ θ : ℝ,
    ∃ v : Plane → ℂ, solution a k θ v

variable {a : Medium} {H : Radial.Profile} {k θ : ℝ} {v : Plane → ℂ}
    {S U : Set Medium} {B : ℝ}

theorem plane_pattern (ex : ExteriorExpansion) (hk : 0 < k) (hv : solution a k θ v) :
    ∃ p, expansion k v p := by
  have hh := scattered_exterior (fun x hx => a.exterior x hx.le) (solution_eq hv)
  rw [← incident_eq,add_sub_cancel_left] at hh
  apply ex k hk v hv.2.1 hv.2.2.1
  intro x hx
  have he := hh.2.2 x hx
  rwa [laplace_eq hv.2.1] at he

theorem all_patterns (d : FixedIncident) (ex : ExteriorExpansion)
    (c : ClassicalFacts H) (ha : ContDiff ℝ 1 a.n) :
    ∃ f : ℝ → Pattern, ∀ k : ℝ, 0 < k →
      ∃ v : ℝ → Plane → ℂ, (∀ θ, solution a k θ (v θ)) ∧ represents k v (f k) := by
  have step (k θ : ℝ) : ∃ (v : Plane → ℂ) (p : ℝ → ℂ),
      0 < k → solution a k θ v ∧ expansion k v p := by
    by_cases hk : 0 < k
    · obtain ⟨v,hv⟩ := d a ha k hk θ
      obtain ⟨p,hp⟩ := plane_pattern ex hk hv
      exact ⟨v,p,fun _ => ⟨hv,hp⟩⟩
    exact ⟨0,0,fun h => (hk h).elim⟩
  choose v p h using step
  let W := fun k t θ => p k θ t
  have hc := c.continuity a.n (original ha) W (by
    intro k hk θ
    obtain ⟨hv,hp⟩ := h k θ hk
    refine ⟨_,solution_eq hv,?_⟩
    rw [← incident_eq,add_sub_cancel_left]
    exact expansion_eq.mp hp)
  have aux (k : ℝ) : ∃ P : Pattern, 0 < k → represents k (v k) P := by
    by_cases hk : 0 < k
    · have hu : Continuous (Function.uncurry (W k)) :=
        hc.comp_continuous (continuous_const.prodMk continuous_id)
          (fun z => ⟨hk,mem_univ z⟩)
      have hm : MemLp (Function.uncurry (W k)) 2 arcPair :=
        (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mpr
          (pairE_integrable (hu.norm.pow 2))
      exact ⟨hm.toLp (Function.uncurry (W k)),fun _ =>
        ⟨Function.uncurry (W k),fun θ => (h k θ hk).2,hm.coeFn_toLp.symm⟩⟩
    exact ⟨0,fun h => (hk h).elim⟩
  choose f hf using aux
  exact ⟨f,fun k hk => ⟨v k,fun θ => (h k θ hk).1,hf k hk⟩⟩

theorem regular_map (d : FixedIncident) (ex : ExteriorExpansion)
    (c : ClassicalFacts H) (hs : ∀ n ∈ U, ContDiff ℝ 1 n.n) :
    ∃ G : Forward, ForwardProblem U G := by
  have h (a : Medium) : ∃ f : ℝ → Pattern, a ∈ U → ∀ k : ℝ, 0 < k →
      ∃ v : ℝ → Plane → ℂ, (∀ θ, solution a k θ (v θ)) ∧ represents k v (f k) := by
    by_cases ha : a ∈ U
    · obtain ⟨f,hf⟩ := all_patterns d ex c (hs a ha)
      exact ⟨f,fun _ => hf⟩
    exact ⟨0,fun h => (ha h).elim⟩
  choose G hG using h
  exact ⟨G,hG⟩

theorem smooth_map (d : FixedIncident) (ex : ExteriorExpansion)
    (c : ClassicalFacts H) (hs : ∀ n ∈ U, ContDiff ℝ ∞ n.n) :
    ∃ G : Forward, ForwardProblem U G :=
  regular_map d ex c (fun a h => (hs a h).of_le (by norm_num))

theorem auxiliary_map (d : FixedIncident) (ex : ExteriorExpansion)
    (c : ClassicalFacts H) (hs : SmoothBound U B) :
    ∃ G : Forward, ForwardProblem U G :=
  smooth_map d ex c (fun a h => (hs a h).1)

theorem dense_of_approx (p : Approx S U) : Dense S U := by
  intro a ha
  obtain ⟨u,hu,h₂,h₀,_⟩ := p a ha
  exact ⟨u,hu,h₂,h₀⟩

#print axioms auxiliary_map
end Helmholtz.Simple.Diff.Regularization
end
