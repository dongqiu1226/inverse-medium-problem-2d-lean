import Helmholtz.P1RayDensity
import Helmholtz.P1RayPositive

/-!
Class C, Lemma 5.5, lines 1629–1685. No Fourier-test, Riesz-integrability,
H¹-density or automatic L²-continuity hypothesis. Ray representation
is required on the whole parameter family, including limiting media.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayCompactness
open Helmholtz.Data MeasureTheory Set
theorem ray_input_of_geometric_estimates {S : Set Medium} (hne : S.Nonempty) {r b : ℝ}
    (hr : 1 < r) (hrb : r < b)
    {A : Type*} [MetricSpace A] [CompactSpace A] (F : A → Medium)
    (cover : S ⊆ range F)
    (J : Medium → Contrast → InData b) (N : A → Test r → State)
    (D : A → Test 1 → OutData b)
    {u : Helmholtz.Interfaces.Rays} {τ : ExitTimes}
    (hsimple : SimpleFamily S) (hrays : OpticalRays S b u τ)
    (hrep : RayRepresentation (range F) b u τ J)
    {L B : ℝ} (hl : 0 ≤ L) (hb : 0 ≤ B)
    (hnormal : ∀ n ∈ S, ∀ v : Contrast, Supported v → ∃ w : Contrast, ∃ R : ℝ,
      (∀ᵐ x ∂(volume : Measure Plane), w x = (Real.sqrt (Real.sqrt (n.n x)))⁻¹ * v x) ∧
      negativeHalf v ≤ L * negativeHalf w ∧
      ‖J n v‖^2 = 2 * (∫ ξ, riesz w ξ) + R ∧ |R| ≤ B * ‖down v‖^2)
    (hcont : ∀ i : Test r, Continuous (fun a => N a i))
    (hforw : ∀ i : Test r, Continuous (fun a => J (F a) i.val))
    (hpair : ∀ a, ∀ v : Contrast, Supported v → ∀ i : Test r,
      inner ℝ (down v) (N a i) = inner ℝ (J (F a) v) (J (F a) i.val))
    (hreg : ∀ a, ∀ z ∈ Limits, (∀ i, inner ℝ z (N a i) = 0) →
      ∃ v : Contrast, Supported v ∧ down v = z ∧ InHOne v)
    (hd : ∀ a, TangentialControl (D a))
    (hadj : ∀ a, ∃ V : Set (OutData b), Dense V ∧ ∀ g ∈ V, ∃ h : InData b,
      ∀ i : Test 1, inner ℝ (D a i) g = inner ℝ (J (F a) i.val) h)
    (hgeom : ∀ a, GeometricVariation b (F a) (D a)) :
    RayInput S b u τ J := by
  have hS : RayRepresentation S b u τ J := fun n hn => hrep n (cover hn)
  exact ray_input_of_variation hne hr hrb F cover J N D hsimple hrays hS hl hb
    hnormal hcont hforw hpair hreg disc_density
    (fun a => P1Positive.ray_continuous (show F a ∈ range F from ⟨a,rfl⟩) hrep)
    hd hadj hgeom

#print axioms ray_input_of_geometric_estimates
end Helmholtz.Interfaces.RayCompactness
end
