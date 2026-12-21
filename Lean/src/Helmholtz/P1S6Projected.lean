import Helmholtz.P1S6PlaneWF
import Helmholtz.P1S6PatchEmitter

/-! Lemma 6.2, lines 2310–2332. Class C. A fixed compact Weyl cutoff of the actual first total field is a directional input. Only pseudolocality of fixed test symbols is used. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model Filter
open scoped Real
namespace Cone

open Hankel
variable (M : Model ℂ) (lee : LeeFlow (Phase ℂ))
  {t : ℕ → ℝ} {χ : ContDiffBump (0:ℂ)} {K : Mask ℂ} {B : ℂ → ℂ}
  {F : ℕ → LocalOp} {u : ℕ → Waves area} {A : Op ℂ LocalOp}
variable {e d : ℂ} {a b w c σ l : ℝ}
variable {N : ℕ → ℝ}

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

/-- The fixed-test case of Zworski, Theorem 8.15. -/
def Pseudolocal (A : Op ℂ LocalOp) :=
  ∀ t : ℕ → ℝ, (∀ i, 0 < t i) → StrictAnti t → Tendsto t atTop (𝓝 0) →
  ∀ v : ℕ → Waves area, Moderate t v →
  ∀ p : Slice ℂ, ContDiff ℝ ∞ p → HasCompactSupport p →
  ∀ x ∈ WF A t (fun i => realOp A (t i) p (v i)), ‖x.1‖ < 4 →
    x ∈ WF A t v ∧ x ∈ tsupport p

def projected (A : Op ℂ LocalOp) (p : Slice ℂ) (F : LocalOp) (h : ℝ) (θ : Angle) :=
  realOp A h p (total M F h θ)

theorem projected_input (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (ht : ∀ i, 0 < t i) (ht' : ∀ i, t i ≤ 1) (hg : ∀ i, GPSDirect (t i) (F i))
    (ha : StrictAnti t) (hl : Tendsto t atTop (𝓝 0))
    (hz : ZeroEstimate A) (hp : LocalPrinciple A lee) (hL : Localization A)
    (hP : Pseudolocal A) (hj : Normalized B) (hu : Fundamental B)
    (hf : ∀ i, Represents area (F i) (radial coordinates (t i) B))
    (θ : ℕ → Angle) (p : Slice ℂ) (hs : ContDiff ℝ ∞ p) (hc : HasCompactSupport p)
    (hcone : ∀ x ∈ tsupport p, l ≤ σ * inner ℝ e x.2) :
    Moderate t (fun i => projected M A p (F i) (t i) (θ i)) ∧
    Directional M A t (fun i => projected M A p (F i) (t i) (θ i)) e d a b w σ l := by
  have hm := total_bound M bg hb ht ht' hg θ
  constructor
  · obtain ⟨j,C,hC,h₁⟩ := hm
    obtain ⟨D,hD⟩ := hz t ht hl (fun _ => p) (fixed hs hc)
    refine ⟨j,|D| * C,by positivity,?_⟩
    filter_upwards [h₁,hD] with i hi hi'
    rw [mul_assoc]
    exact ((realOp A (t i) p).le_opNorm _).trans
      (mul_le_mul (hi'.trans (le_abs_self _)) hi (norm_nonneg _) (abs_nonneg _))
  intro x hx hd _
  have hd' : ‖x.1‖ < 4 := by linarith
  obtain ⟨hx',hx''⟩ := hP t ht ha hl _ hm p hs hc x hx hd'
  have h₀ : Moderate t (fun _ => (0:Waves area)) :=
    ⟨0,0,le_rfl,Eventually.of_forall fun i => by simp⟩
  have he := hp M (fun z => by linarith [(bg.range z).1]) t ht ha hl _ _ hm h₀
    (fun i => total_weak M bg hb (ht i) (ht' i) (hg i) hj hu (hf i) (θ i))
  exact ⟨(he x hx' hd' (zero_wf ht ha hl hL hd')).1,hcone x hx''⟩


#print axioms Pseudolocal
#print axioms projected
#print axioms projected_input
end Cone
end Helmholtz.Instability.P1HS

