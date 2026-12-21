import Helmholtz.P1S6PlaneTotal
import Helmholtz.P1S6FourierSupport
import Helmholtz.P1S6ResolventFlow

/-! Lemma 6.2, lines 2310–2332. Class C. An arbitrary sequence of incident directions has characteristic semiclassical wavefront on the background. The equation and polynomial bound are consequences of the free kernel data. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model Filter
open scoped Real
namespace Cone

open Hankel
variable (M : Model ℂ) (lee : LeeFlow (Phase ℂ))
  {t N : ℕ → ℝ} {χ : ContDiffBump (0:ℂ)} {K : Mask ℂ} {B : ℂ → ℂ}
  {F : ℕ → LocalOp} {u : ℕ → Waves area} {A : Op ℂ LocalOp}

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

theorem zero_wf (ht : ∀ i, 0 < t i) (ha : StrictAnti t) (hl : Tendsto t atTop (𝓝 0))
    (hL : Localization A) {x : ℂ × ℂ} (hd : ‖x.1‖ < 4) :
    x ∉ WF A t (fun _ => 0) := by
  have h₀ : Moderate t (fun _ => (0:Waves area)) :=
    ⟨0,0,le_rfl,Eventually.of_forall fun i => by simp⟩
  refine (hL t ht ha hl _ h₀ x hd).mpr ⟨1,zero_lt_one,fun φ _ _ _ d => ?_⟩
  exact ⟨0,Eventually.of_forall fun i ξ _ => by simp [sample]⟩

theorem plane_wf (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (ht : ∀ i, 0 < t i) (ht' : ∀ i, t i ≤ 1) (hl : Tendsto t atTop (𝓝 0)) (ha : StrictAnti t)
    (hp : LocalPrinciple A lee) (hL : Localization A)
    (hj : Normalized B) (hu : Fundamental B)
    (hf : ∀ i, Represents area (F i) (radial coordinates (t i) B))
    (hg : ∀ i, GPSDirect (t i) (F i)) (θ : ℕ → Angle)
    (x : ℂ × ℂ) (hx : x ∈ WF A t (fun i => total M (F i) (t i) (θ i)))
    (hd : x.1 ∈ tsupport M.χ) : M.Char x := by
  have h₀ : Moderate t (fun _ => (0:Waves area)) :=
    ⟨0,0,le_rfl,Eventually.of_forall fun i => by simp⟩
  have he := hp M (fun z => by linarith [(bg.range z).1]) t ht ha hl _ _
    (total_bound M bg hb ht ht' hg θ) h₀
    (fun i => total_weak M bg hb (ht i) (ht' i) (hg i) hj hu (hf i) (θ i))
  have h₁ : ‖x.1‖ < 4 := by linarith [(bg.inside x.1 hd).1]
  exact (he x hx h₁ (zero_wf ht ha hl hL h₁)).1


#print axioms zero_wf
#print axioms plane_wf
end Cone
end Helmholtz.Instability.P1HS

