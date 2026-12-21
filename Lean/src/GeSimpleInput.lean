import GeRayStationary

/-!
Appendix B.2, lines 2982–2985. Candidate external fact, pending reference.
The openness of simplicity at the flat disk and smooth dependence
of the inverse exponential map are isolated for arbitrary real
parameter families. No estimates for parameter derivatives or any
part of a stationary phase comparison appear in this input.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

abbrev Window := Ioo (-1:ℝ) 1
abbrev MetricFamily := Plane → ℝ → ℝ

def familyAt (M : MetricFamily) (u : ℝ) : Plane → ℝ := fun y ↦ M y u

def travel (M : MetricFamily) (z z' : Plane) (u : ℝ) :=
  sInf (values (familyAt M u) z z')

def WindowC (r : ℕ) (M : MetricFamily) : Prop :=
  ∀ z ∈ U, ∀ u ∈ Window, NearC r (Function.uncurry M) (z,u)

def NearFlat (δ : ℝ) (M : MetricFamily) :=
  ∀ u ∈ Window, ∀ z ∈ U, ∀ k : ℕ, k ≤ 2 →
    ‖iteratedFDeriv ℝ k (fun y ↦ M y u - 1) z‖ ≤ δ

def RayC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ) (f : ℝ → ℝ → E) :=
  ∀ t ∈ seg, ∀ u ∈ Window, NearC r (track f) (t,u)

def diskRay (M : MetricFamily) (z z' : Plane) (x p : Trajectory)
    (g : Multiplier) (t u : ℝ) : Prop :=
  x t u ∈ K ∧ ‖p t u‖^2 = M (x t u) u ∧
    g t u * M (x t u) u = travel M z z' u

def canonical (M : MetricFamily) (x p : Trajectory) (g : Multiplier) (t u : ℝ) : Prop :=
  positionLaw x p g (t,u) ∧ ∀ l : Fin 2, HasDerivAt (fun s ↦ p s u l)
    (g t u * (fderiv ℝ (familyAt M u) (x t u) (basisVec l) / 2)) t

def RayFamily (r : ℕ) (M : MetricFamily) (z z' : Plane) (x p : Trajectory)
    (g : Multiplier) : Prop :=
  RayC r x ∧ RayC r p ∧ RayC r g ∧
    (∀ u ∈ Window, x 0 u = z ∧ x 1 u = z') ∧
    (∀ t ∈ seg, ∀ u ∈ Window, diskRay M z z' x p g t u) ∧
    (∀ t ∈ interiorTime, ∀ u ∈ Window, canonical M x p g t u)

/-- Pending B reference. C² openness at the Euclidean disk and ordinary
finite-dimensional endpoint dependence for simple positive conformal
metrics. The threshold is independent of the family and its higher
derivatives. The normalized momentum has unit Hamiltonian energy. -/
def SimpleEndpoint : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℕ, 2 ≤ r → ∀ M : MetricFamily, WindowC (r+1) M →
    NearFlat δ M → (∀ z ∈ U, ∀ u ∈ Window, 0 < M z u) →
    ∀ z ∈ K, ∀ z' ∈ K, z ≠ z' →
      ∃ (x p : Trajectory) (g : Multiplier), RayFamily r M z z' x p g

def scaledMetric (μ : MetricJet) (J : ℕ) (h : ℝ) : MetricFamily :=
  fun z s ↦ metricValue μ J z (s/h)

def scaledBound (J : ℕ) (μ : MetricJet) (C h m : ℝ) : Prop :=
  ∀ i ≤ J+1, ∀ j ≤ J+2, ∀ z ∈ U, ∀ t : ℝ, |t| ≤ 1 →
    ‖iteratedFDeriv ℝ j
      (fun w ↦ iteratedDeriv i (fun s : ℝ ↦ metricValue μ J w (s/h) - 1) t) z‖ ≤
      C * h^(m-1-(j:ℝ))

def usable (J : ℕ) (μ : MetricJet) (Φ : PhaseJet) (C h m : ℝ) : Prop :=
  MetricSmooth J μ ∧ PhaseSmooth J Φ ∧ base_phase Φ ∧ Eikonal μ Φ J ∧
    scaledBound J μ C h m

theorem input_data {μ : ℝ → MetricJet} {Φ : ℝ → PhaseJet} {J : ℕ} {m : ℝ}
    (hi : TravelInput J m μ Φ) :
    1 ≤ J ∧ 5 ≤ m ∧ ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧
      ∀ h ∈ Ioo 0 h₀, usable J (μ h) (Φ h) C h m := by
  obtain ⟨hJ,hm,C,h₀,hC,hh₀,h⟩ := hi
  refine ⟨hJ,hm,C,h₀,hC,hh₀,?_⟩
  intro u hu
  obtain ⟨hc,hb,he,hd⟩ := h u hu
  exact ⟨fun i hi ↦ (hc i hi).1,fun i hi ↦ (hc i hi).2.1,hb,he,hd⟩

#print axioms input_data
end Helmholtz.Concentration.BTwo.Ge
end
