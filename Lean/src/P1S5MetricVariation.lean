import P1S5GapFactor
import P1S5SecantLimit

/-!
Class C. Lemma 5.5, source/main.tex 1678–1684.
No first variation or derivative of an X-ray transform is assumed.
Only the smoothness of the true distance gap and the geometric
properties of individual metrics enter the perturbation argument.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
set_option maxHeartbeats 1400000
variable {b T : ℝ} {n : Medium} {u : Rays} {τ : ExitTimes}
  {f g : Plane → ℝ} {v : Contrast} {E : EndpointChange b} {F : ArcPair × ℝ → ℝ}
variable {H : Cylinder}
open Helmholtz.Simple
open Helmholtz.Simple.OpticalComparison (speed length travel gap Minimizing Joint Incoming FlatDiagonal tangent)
variable {a d : Medium} {γ η : OpticalComparison.Rays} {t : ℝ}

def BoundaryGeometry (b : ℝ) (a : Medium) (γ : OpticalComparison.Rays)
    (p : OpticalComparison.Boundary) : Prop :=
  Minimizing b a γ ∧ Joint γ ∧ Incoming b (travel a γ) p ∧
    OpticalComparison.Santalo b a γ p

def MetricVariations (b : ℝ) (a : Medium) (γ : OpticalComparison.Rays) : Prop :=
  ∀ f : Plane → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ ball (0:Plane) 1 →
    ∃ (d : ℝ → Medium) (η : ℝ → OpticalComparison.Rays)
      (q : ℝ → OpticalComparison.Boundary) (L : ArcPair × ℝ → ℝ),
      ContDiff ℝ 2 L ∧ (∀ z, L (z,0) = 0) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), (∀ x, (d t).n x = a.n x + t * f x) ∧
        BoundaryGeometry b (d t) (η t) (q t) ∧
        ∀ s r, gap (d t) a (η t) γ s r = L ((s,r),t)

def TimeParameter (H : Cylinder) (T : ℝ) (a : Medium) (γ : OpticalComparison.Rays) : Prop :=
  ∀ f : Plane → ℝ, Continuous f → tsupport f ⊆ ball (0:Plane) 1 →
    ∀ z : ArcPair, timeRow T (H.integrand f) z =
      length (fun x => f x / speed a x) (γ z.1 z.2)

theorem metric_variation {p : OpticalComparison.Boundary}
    (h : BoundaryGeometry b a γ p) (hv : MetricVariations b a γ)
    (ht : TimeParameter H T a γ)
    (hz : ∀ d η q, BoundaryGeometry b d η q → (∀ x, 1 ≤ ‖x‖ → d.n x = a.n x) →
      FlatDiagonal b (gap d a η γ)) :
    GeometricVariation b a (H.tangentData b T) := by
  refine ⟨γ,p,h.1,h.2.1,h.2.2.1,h.2.2.2,?_⟩
  intro i
  obtain ⟨f,hf,hk,hs,he⟩ := i.property
  have hi : TestSource f i.val := ⟨hf.of_le (by norm_cast),hk,he⟩
  obtain ⟨d,η,q,L,hL,h₀,hnear⟩ := hv f hf hk hs
  obtain ⟨G,hG,hg⟩ := gap_factor hL h₀
  have hval (z : ArcPair) : G (z,0) = (2:ℝ)⁻¹ * H.row T i z := by
    rw [Cylinder.row,(testRep_spec i).unique hi,ht f hf.continuous hs]
    apply secant_zero hG h.1 hf.continuous
    filter_upwards [hnear] with t h₁
    exact ⟨d t,η t,h₁.1,h₁.2.1.1,fun s r => (h₁.2.2 s r).trans (hg (s,r) t)⟩
  refine ⟨d,η,q,fun t => t • secantData b hG t,?_,secant_limit hG hval⟩
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds] with t h₁
  obtain ⟨hd,ha,hgap⟩ := h₁
  have ht' (s r : ℝ) := (hgap s r).trans (hg (s,r) t)
  refine ⟨?_,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,hz _ _ _ ha ?_,
    secant_second hG ht',secant_measure hG ht' b⟩
  · filter_upwards [he] with x hx
    rw [hd,hx]
  intro x hx
  rw [hd,(hi.outside hx).1,mul_zero,add_zero]

#print axioms metric_variation
end Helmholtz.Interfaces.RayForms
end
