import P1S5CylinderTime
import P1S5PlanarSource
import P1S5EndpointVariation

/-!
Class C. Lemma 5.5, source/main.tex 1678–1684.
Use a finite cylinder in endpoint coordinates. P and W are the
extended position and optical density. The extensions need be
physical only inside the support disk. A cut off away from glancing
is allowed whenever its contribution and derivative vanish.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayForms
open Helmholtz.Data Helmholtz.Interfaces.RayCompactness
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
set_option maxHeartbeats 1400000
variable {b T : ℝ} {n : Medium} {u : Rays} {τ : ExitTimes}
  {f g : Plane → ℝ} {v : Contrast} {E : EndpointChange b} {F : ArcPair × ℝ → ℝ}

structure Cylinder where
  P : ArcPair × ℝ → Plane
  W : ArcPair × ℝ → ℝ
  position : ContDiff ℝ 1 P
  density : ContDiff ℝ 1 W

def Cylinder.silent (H : Cylinder) (p : ArcPair × ℝ) :=
  1 ≤ ‖H.P p‖ ∨ (H.W p = 0 ∧ dArc H.W p = 0)

structure CylinderChart (H : Cylinder) (E : EndpointChange b)
    (n : Medium) (u : Rays) (τ : ExitTimes) (T : ℝ) : Prop where
  compact : ∃ K : Set ArcPair, IsCompact K ∧ ∀ᵐ q ∂incomingMeasure b, E.endpoint q ∈ K
  away : ∀ z ∉ E.region, ∀ᶠ y in 𝓝 z, ∀ t ∈ Icc 0 T, H.silent (y,t)
  flight : ∀ᵐ q ∂incomingMeasure b, τ n q ≤ T ∧ ∀ t ∈ Icc 0 T,
    let p := (E.endpoint q,t)
    let x := (u n q t).1
    (t ≤ τ n q ∧ ‖x‖ < 1 → H.P p = x ∧ H.W p = (n.n x)⁻¹) ∧
    (τ n q < t ∨ 1 ≤ ‖x‖ → H.silent p)

def Cylinder.integrand (H : Cylinder) (f : Plane → ℝ) := H.W * (f ∘ H.P)
def Cylinder.row (H : Cylinder) (T : ℝ) (i : Test 1) :=
  timeRow T (H.integrand (testRep i))

def Cylinder.factors (H : Cylinder) (n : Medium) (p : ArcPair × ℝ) : Fin 3 → ℝ :=
  ![n.n (H.P p) * dArc H.W p, n.n (H.P p) * H.W p * dArc H.P p 0,
    n.n (H.P p) * H.W p * dArc H.P p 1]

def Cylinder.coeffs (H : Cylinder) (E : EndpointChange b) (n : Medium) : RayCoeffs :=
  fun q t => H.factors n (E.endpoint q,t)

theorem Cylinder.regular (H : Cylinder) (hf : TestSource f v) :
    ContDiff ℝ 1 (H.integrand f) := H.density.mul (hf.regular.comp H.position)

theorem Cylinder.row_regular (H : Cylinder) (T : ℝ) (i : Test 1) :
    ContDiff ℝ 1 (H.row T i) := time_regular (H.regular (testRep_spec i)) T

theorem Cylinder.slope (H : Cylinder) (hf : TestSource f v) (p : ArcPair × ℝ) :
    dArc (H.integrand f) p =
    H.W p * fderiv ℝ f (H.P p) (dArc H.P p) + f (H.P p) * dArc H.W p := by
  have hd := (H.density.differentiable (by norm_num) p).hasFDerivAt.mul
    ((hf.regular.differentiable (by norm_num) (H.P p)).hasFDerivAt.comp p
      (H.position.differentiable (by norm_num) p).hasFDerivAt)
  rw [dArc,integrand,hd.fderiv]
  rfl

theorem Cylinder.silent_zero (H : Cylinder) {i : Test 1} (hf : TestSource f i.val)
    {p : ArcPair × ℝ} (hp : H.silent p) :
    H.integrand f p = 0 ∧ dArc (H.integrand f) p = 0 := by
  rw [H.slope hf]
  rcases hp with h | ⟨h₁,h₂⟩
  · obtain ⟨h₁,h₂⟩ := hf.outside h
    simp [integrand,h₁,h₂]
  simp [integrand,h₁,h₂]

#print axioms Cylinder.regular
#print axioms Cylinder.row_regular
#print axioms Cylinder.slope
#print axioms Cylinder.silent_zero
end Helmholtz.Interfaces.RayForms
end
