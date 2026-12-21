import Helmholtz.P1S6WeakResolvent
import Helmholtz.P1S6EmissionSignal
import Helmholtz.P1S6Wavefront

/-! Lemma 6.2, lines 2310–2332. Class C. Absence of incoming wavefronts is an output of the oscillatory kernel estimate. No propagation hypothesis enters this step. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model Filter
open scoped Real
namespace Cone


open TestSpace Hankel
variable (M : Model ℂ)
  {t : ℕ → ℝ} {χ : ContDiffBump (0:ℂ)} {K : Mask ℂ} {B : ℂ → ℂ}
  {F : ℕ → LocalOp} {u : ℕ → Waves area} {A : Op ℂ LocalOp}

theorem incoming_empty (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (ht : ∀ i, 0 < t i) (ht' : ∀ i, t i ≤ 1) (hl : Tendsto t atTop (𝓝 0))
    (hk : Realizes volume (density χ) K) (hr : 2*π*χ.rOut ≤ 1/32)
    (hw : WeylTest coordinates K A) (hz : ZeroEstimate A)
    (hB : Outgoing B) (hu : Fundamental B)
    (hf : ∀ i, Represents area (F i) (radial coordinates (t i) B))
    (hg : ∀ i, GPSDirect (t i) (F i))
    (hsrc : ∀ i, sourceCut (u i) = u i) (hm : Moderate t u) :
    Disjoint (WF A t (fun i => R M (F i) (u i))) incomingZone := by
  have he (i : ℕ) := background_eq M bg hb (ht i) (ht' i) (hg i)
  apply disjoint_left.mpr
  intro p hp hi
  obtain ⟨a,ha,hs,hp'⟩ := zone_bump hi
  exact hp ⟨a,ha,hs.compact,hp',outgoing_action (G:=fun i => R M (F i)) ht ht' hl
    hk hr (mask_rapid_cutoff hk) hw hz hB hu hf (fun i => (he i).1)
    (fun i => (he i).2) (background_shade M bg hb) hsrc hm ha hs⟩


#print axioms incoming_empty
end Cone
end Helmholtz.Instability.P1HS

