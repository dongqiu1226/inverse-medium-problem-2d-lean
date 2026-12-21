import WFB2AffineVariation
import WFB2PerturbFamily

/-! Lemma 5.5. The perturbation step now only calls geometry of
actual boundary rays: minimizing, Santaló, the ODE, and C² launch
velocity away from the geometric diagonal. -/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Simple Helmholtz.P1S5Prior Helmholtz.Convexity
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
open Helmholtz.Simple.OpticalComparison (speed Minimizing Allowed point Joint)
variable {S : Set Medium} {b : ℝ} {a : Medium} {γ : OpticalComparison.Rays}

def BoundaryODE (b : ℝ) (a : Medium) (γ : OpticalComparison.Rays) : Prop :=
  ∀ s r, ∃ v : Plane, ∃ Z : ℝ → Plane × Plane,
    solution a (OpticalComparison.point b s) v Z ∧ γ s r = fun t => (Z t).1

theorem fixed_speed_of_solution (hb : 1 < b) (ha : Differentiable ℝ a.n)
    (h : BoundaryODE b a γ) : FixedSpeed a γ := by
  intro s r u _
  obtain ⟨v,Z,hZ,hγ⟩ := h s r
  have he := metric_speed ha hZ u
  rw [a.exterior (OpticalComparison.point b s) (by rw [boundary_radius hb]; exact hb.le),one_mul] at he
  rw [hγ,(components hZ u).1.deriv,(components hZ 0).1.deriv,hZ.1]
  change Real.sqrt (a.n (Z u).1) * ‖(Z u).2‖ = ‖v‖
  rw [← Real.sqrt_sq (norm_nonneg v),← he,Real.sqrt_mul (a.pos _).le,
    Real.sqrt_sq (norm_nonneg _)]

/-- The missing simple-geodesic construction. Only the gradient of the
initial velocity with respect to the endpoint/perturbation variables and
its first derivatives have to be controlled locally off the diagonal.
The initial velocity itself is taken from the same minimizing curves. -/
def BoundaryLaunchFamily (b : ℝ) (a : Medium) : Prop :=
  ∀ (f : Plane → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ ball (0:Plane) 1 →
    ∀ d : ℝ → Medium, d 0 = a →
    (∀ᶠ t in 𝓝 (0:ℝ), (∀ x, (d t).n x = a.n x + t * f x) ∧ ContDiff ℝ 4 (d t).n) →
    ∃ (η : ℝ → OpticalComparison.Rays) (q : ℝ → OpticalComparison.Boundary),
      ∀ᶠ t in 𝓝 (0:ℝ), BoundaryGeometry b (d t) (η t) (q t) ∧ BoundaryODE b (d t) (η t) ∧
      ∀ z : ArcPair, OpticalComparison.point b z.1 ≠ OpticalComparison.point b z.2 →
        ContDiffAt ℝ 2 (launchVelocity η) (z,t)

theorem metric_variations_of_launch (hs : SimpleFamily S) (p : Param S)
    (hb : 1 < b) (hm : Minimizing b (media hs p) γ) (hj : Joint γ)
    (h : BoundaryLaunchFamily b (media hs p)) :
    MetricVariations b (media hs p) γ := by
  intro f hf hc hk
  obtain ⟨d,hd₀,hd⟩ := uniform_test_media hs hf hk
  have hp := hd.mono (fun _ ht => ht p)
  obtain ⟨η,q,hq⟩ := h f hf hc hk (d p) (hd₀ p) hp
  have hL : SmoothLaunch b (d p) η := by
    filter_upwards [hp,hq] with t ht ht'
    exact ⟨ht'.1.1,fixed_speed_of_solution hb (ht.2.differentiable (by norm_num)) ht'.2.1,
      ht'.2.2⟩
  obtain ⟨L,hreg,h₀,hg⟩ := gap_from_launch hb hm hj (hd₀ p) hL
  refine ⟨d p,η,q,L,hreg,h₀,?_⟩
  filter_upwards [hp,hq,hg] with t ht ht' he
  exact ⟨ht.1,ht'.1,he⟩

#print axioms fixed_speed_of_solution
#print axioms metric_variations_of_launch
end Helmholtz.Interfaces.RayForms
end
